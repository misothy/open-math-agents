# R266 — Verification recovery path

Current branch Actions list still exposes no R257–263 run. No direct dispatch operation is available to the connected tool; the local container lacks Lean, Lake, Elan, and a GitHub release URL failed DNS resolution. No explanation of the remote Actions absence has been established. The prior 506 verified reports are unchanged. The 45 additional targets are unverified, not known failures.

The local runner [recover_audits_R266.py](recover_audits_R266.py) reads the three exact source blobs at research commit 8d1fd56147992309c09f3a30f1a67d81be5cb55f and requires the formal-conjectures checkout at 9097e2f90e66d2f6244209cb1c07f7120d17ec53. It runs each source independently under Lake, preserves full logs and Lean version, checks exit status, exact declaration set, duplicate reports and permitted axioms. It writes temporary Lean files only under the FC checkout, removes those files, and does not commit/push or modify the research working tree. Optional cache retrieval writes standard Mathlib cache files. It does not install Elan or acquire credentials. This checks only the actual 45 named statements, not all written theorems.

Local setup example (WSL/Linux, Python 3, Git, Elan/Lake already installed; use fresh directories):

```bash
git clone --branch riemann/research-library-r202 https://github.com/misothy/open-math-agents.git riemann-audit
git init fc-audit
git -C fc-audit remote add origin https://github.com/google-deepmind/formal-conjectures.git
git -C fc-audit fetch --depth 1 origin 9097e2f90e66d2f6244209cb1c07f7120d17ec53
git -C fc-audit checkout --detach FETCH_HEAD
python3 riemann-audit/research/riemann/library/recover_audits_R266.py --self-test
python3 riemann-audit/research/riemann/library/recover_audits_R266.py --repo riemann-audit --fc fc-audit --out riemann-audit-logs --get-cache
```

If the pinned cache setup fails, inspect cache.log; do not silently substitute a different Lean version. A completed run produces summary.json and each source log, including failures. Return these for review. The script was Python-compiled and executed in self-test mode (six parser controls, manifest total 45), but the actual Lean/Lake orchestration could not be exercised here. No success claim for it beyond the parser. If installation or cache is unavailable, the blocker remains.
