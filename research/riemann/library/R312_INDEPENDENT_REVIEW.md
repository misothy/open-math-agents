# R312 independent oracle and publication recovery — 2026-11-30

Misothy / Project Riemann. This is a recovery/verification checkpoint, not R313–315 mathematical theorem completion. Latest locally completed theorem checkpoint R312; last confirmed remote R303 (32b43fa0b0529d171ae4a09642675615267163d7). New HEAD request returned HTTP429 heavy server load; no subsequent GitHub requests, PR creation or credit claim. Existing 403 not retried. No executable Lean/Lake/Elan/gh in chat runtime; 506 historical confirmed reports, 45 outstanding unchanged. Original R200 and missing R6–10 unavailable. No claim of independent originality.

## Independent oracle

The new Python audit imports the R312 prover unchanged. Its oracle computes the permanent by generic subset matching DP over the full effective sparse matrix, without the component decomposition, compressed matrix or local message-passing algorithm. For each coordinate, recompute permanents at challenge 0, 1, and a fixed independently drawn non-Boolean value; check both endpoints and their linear interpolation. Also check terminal evaluations, full/sparse order compatibility and the exact missing-coordinate factor identity under identical per-coordinate challenges. All selected challenges exclude 0 and 1, including moduli 6 and 8. Test stars, paths, cycles, forced rows, parallel edges, multiple trees, randomized supports with a planted matching and an infeasible control, up to 12 rows, with signed/zero-divisor behavior represented by residue rings. No claim of adaptive adversarial challenge selection in this new audit; previous audit already exercised adaptive challenges.

Executed results: 53 matrices, 106 transcripts, 8,788 endpoint checks, 4,394 non-Boolean interpolation checks, 13,394 general permanent calls, 2,209,660 oracle transitions, 837 comparisons with both endpoints nonzero, 2,400 unsupported-coordinate checks, 53 full/sparse terminal identities. All pass. The three earlier archive audits also reran byte-identically. This is independent implementation evidence, not independent human review, a universal proof or a kernel verdict.

## Publication recovery

The prior recovery script modifies a clean source checkout sequentially, so a failed write could leave partial changes. A new owner-side offline bundle preparer uses a disposable local clone, checks branch/HEAD/clean status, verifies a full package manifest and reruns the three original audits plus the independent audit, stages only an exact allowlist, builds a single commit in the disposable clone and verifies a Git bundle before exposing it. The original source branch, index and working tree are not changed; no network access, push, upstream PR or automatic publication. A normal authorized owner can inspect/import that bundle after resolving the actual live remote checkpoint. If remote differs from R303, stop and reconcile manually. Do not retry rate-limited service by alternate identities or bypass integration permissions.

## Next

Publication recovery and authorized official candidate conversion first. Re-read current rules, exact target/prerequisite/competitor status and checker before any official submission. Actual Lean recovery and exact historical main-theorem work remain open. No new mathematical iteration count assigned to this operational review.
