#!/usr/bin/env python3
"""Read-only research source extraction and pinned Lean audit; no GitHub credentials needed."""
import argparse
import collections
import json
from pathlib import Path
import re
import subprocess
import tempfile

REF = '8d1fd56147992309c09f3a30f1a67d81be5cb55f'
FC_REF = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
TARGETS = [
    ('research/riemann/query/R257_R259.lean', '90f082ba941111f40f11eda2d596e2966d714705', 'RiemannR257R259', 'difference_supported no_collision decoder_yes decoder_no sparse_support sparse_syndrome sparse_representative private_injective private_surjective cell_add cell_sub fiberEquiv equal_fiber_card sum_dom event_gap'),
    ('research/riemann/ips/R260_R262.lean', 'd0e01b62d268d8659b77cadafe32b957931b8189', 'RiemannR260R262', 'geom_telescopes frob_leaf frob_product indicator_leaf weighted_product weighted_add weighted_sub correction_zero correction_full correction_factor hilbert_full normalized_zero quotient_lift quotient_normalized_lift block_snoc block_difference reciprocal_step delta_closed crt_coordinate'),
    ('research/riemann/ips/R263.lean', '1812436695ca01ab7af7416a7fd25d07865a779f', 'RiemannR263', 'mon_insert_absent mon_erase mon_normalization affine_term affine_normalization certificate_zero certificate_full boolean_affine coefficient_step reciprocal_distinct linear_leaf_required'),
]
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
PATTERN = re.compile(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")


def audit_log(output, namespace, names, returncode):
    expected = {namespace + '.' + n for n in names.split()}
    matches = PATTERN.findall(output)
    counts = collections.Counter(name for name, _ in matches)
    extra = sorted(set(counts) - expected)
    missing = sorted(expected - set(counts))
    repeated = sorted(name for name, count in counts.items() if count != 1)
    forbidden = {name: sorted(set(x.strip() for x in axioms.split(',') if x.strip()) - ALLOWED) for name, axioms in matches if set(x.strip() for x in axioms.split(',') if x.strip()) - ALLOWED}
    passed = returncode == 0 and not (extra or missing or repeated or forbidden)
    return dict(passed=passed, expected=len(expected), reports=len(matches), extra=extra, missing=missing, repeated=repeated, forbidden=forbidden, returncode=returncode)


def self_test():
    a = "'T.a' depends on axioms: [propext, Quot.sound]\n'T.b' does not depend on any axioms\n"
    cases = [(a, 0, True), (a, 1, False), (a.splitlines()[0], 0, False), (a + a, 0, False), (a.replace('propext', 'sorryAx'), 0, False), (a + "'T.c' does not depend on any axioms\n", 0, False)]
    for log, code, want in cases:
        assert audit_log(log, 'T', 'a b', code)['passed'] == want
    assert sum(len(t[3].split()) for t in TARGETS) == 45
    print('6 parser controls passed; manifest contains 45 expected reports. No Lean execution.')


def git(path, *args):
    return subprocess.check_output(['git', '-C', str(path), *args])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path)
    parser.add_argument('--fc', type=Path)
    parser.add_argument('--out', type=Path, help='New directory for logs and summary')
    parser.add_argument('--get-cache', action='store_true', help='Explicitly run lake exe cache get in the pinned FC checkout')
    parser.add_argument('--self-test', action='store_true')
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return 0
    if not (args.repo and args.fc and args.out):
        parser.error('--repo, --fc, --out required unless --self-test')
    repo, fc, out = (p.resolve() for p in (args.repo, args.fc, args.out))
    if git(fc, 'rev-parse', 'HEAD').decode().strip() != FC_REF:
        raise SystemExit('Wrong formal-conjectures checkout; expected ' + FC_REF)
    if git(fc, 'status', '--porcelain', '--untracked-files=no'):
        raise SystemExit('Pinned formal-conjectures checkout has tracked modifications')
    sources = []
    for path, blob, namespace, names in TARGETS:
        spec = REF + ':' + path
        if git(repo, 'rev-parse', spec).decode().strip() != blob:
            raise SystemExit('Wrong source blob: ' + path)
        sources.append((Path(path).name, git(repo, 'show', spec), namespace, names))
    out.mkdir(parents=True, exist_ok=False)
    summary = dict(source_commit=REF, formal_conjectures_commit=FC_REF, results=[])
    version = subprocess.run(['lake', 'env', 'lean', '--version'], cwd=fc, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    (out / 'lean-version.txt').write_text(version.stdout, encoding='utf-8')
    if version.returncode:
        raise SystemExit('Pinned Lean unavailable; see lean-version.txt')
    if args.get_cache:
        with (out / 'cache.log').open('w', encoding='utf-8') as log:
            subprocess.run(['lake', 'exe', 'cache', 'get'], cwd=fc, stdout=log, stderr=subprocess.STDOUT, check=True)
    with tempfile.TemporaryDirectory(prefix='RiemannAudit', dir=fc) as temp:
        for name, data, namespace, names in sources:
            path = Path(temp) / name
            path.write_bytes(data)
            result = subprocess.run(['lake', 'env', 'lean', str(path)], cwd=fc, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            (out / (name + '.log')).write_text(result.stdout, encoding='utf-8')
            record = audit_log(result.stdout, namespace, names, result.returncode)
            summary['results'].append(dict(file=name, **record))
            print(name, 'PASS' if record['passed'] else 'FAIL')
    summary['passed'] = all(r['passed'] for r in summary['results'])
    summary['confirmed_reports'] = sum(r['expected'] for r in summary['results'] if r['passed'])
    (out / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n', encoding='utf-8')
    return 0 if summary['passed'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
