# Project Riemann 2.0 — CHANGELOG

## 2026-12-02 — approved strategic reset
- Preserve R1–R363 history at c533160da7820cf80199056d64e3b097cdb3cedb; verified archive-r363. Historical full changelog remains on the archive branch.
- Fast-forward fork main from 46ce1c44272b5fd776ef344cd6ec53a10b9f2e5f to e190ae417c71bf77fd36dc80ff3149347ee3079b (169893 upstream commits, no force). Initial compare of a transient upstream ref returned 404; resolved a verified descendant before update.
- New branch riemann/v2-research based on synchronized main; transplant historical research subtree only, do not transplant stale tools, proof files or old workflow suite. Keep upstream current checker and client. New v2 policy supersedes iteration quota and sets 70/30 effort split, single original manuscript focus, official acceptance gates.
- Existing blockers: local Lean/Lake/Elan/gh absent and DNS unavailable; required owner rejection endpoint inaccessible; earlier upstream PR permission 403 unresolved. No new proof, lease, kernel verdict or official acceptance. Existing R363 checkpoint and historical 506/45 and one merge unchanged.
- Introduce pinned CI recovery workflow on v2 (subject to actual workflow registration and execution) and owner-side runbook. Do not assume a workflow definition constitutes a successful run.
