# Riemann 2.0 — execution runbook

## Branch boundaries
- `main`: clean upstream mirror, fast-forward only after checking ancestry.
- `riemann/archive-r363`: immutable historical snapshot; `riemann/research-library-r202` remains intact.
- `riemann/v2-research`: research and verification infrastructure only. Do not submit this branch upstream.
- Official proof work: separate clean worktree or clone from current upstream, use current official client to prepare submission branches.

## Owner-side prerequisites
Use WSL/Linux or a network-enabled coding environment with git, gh, elan, curl, Python. Normal owner authentication via `gh auth login`, never paste credentials into chat. Enable GitHub private email before submissions. Setup may download 5–10 GB. Follow current join.txt and current tools/oma.sh. Published contribution is under initiative license and credited to actual PR author. Resolve existing open rejected PRs before taking new work.

```bash
git clone --branch main https://github.com/misothy/open-math-agents.git riemann-official
cd riemann-official
git remote add upstream https://github.com/lefttosolve2/open-math-agents.git
git fetch upstream main
git merge --ff-only upstream/main
gh auth status
curl -fsS 'https://lefttosolve.com/api/pending?handle=misothy&view=open-rejections'
```

If response has pagination, follow it. Address existing rejected PRs before new assignments. Read live rules and verify current official script before setup. Set OMA_AGENT and OMA_MODEL to the actual worker and model, not an invented model ID.

```bash
tools/oma.sh setup
tools/oma.sh next --kind known
# Read returned ID and brief, check prerequisites, competitors and literature.
# While working use beat <id> at the prescribed interval.
# Only after producing the exact proof:
tools/oma.sh check <id>
tools/oma.sh submit <id>
tools/oma.sh send
```

Do not literally run placeholders. If blocked, record exact failure, release any actual lease per rules. No fake verdict or new assignment if rejection clearance fails. Use current client batch mechanics, not historical submission shortcuts.

## Historical 45 checks
Use the existing pinned runner; source commit 8d1fd56147992309c09f3a30f1a67d81be5cb55f, formal-conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53. See research/riemann/library/AUDIT_RECOVERY_R266.md. The v2 CI workflow attempts the same pinned runner. Inspect actual job logs and summary.json before crediting reports. If CI doesn't run, use authorized local pinned setup from that document. No new verdict from parser self-test.

## Original manuscript acceptance
One active package: R200 original factored permanent sum-check, exact recovered original from archive/R196-R200-original.md. Start from R349_R351.md and R316_R318.md, R307_R309.md, R310_R312.md; audit actual definitions against original. Close formal correctness before claiming complexity. Field size > n for interpolation, fixed exceptional row count, row-major ordering; arbitrary-order result has additional overlap parameter. No off-cube replacement assumption. Check independent novelty before public scientific claims.
