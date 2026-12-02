# Competition queue — R351 current disposition

**Current active prepared candidates: Pudlak H2 (shorter-record only) and Erdős102 H1 (uncompiled; eligibility not confirmed). R286 averaging retired; #161655 has a shorter competing proof. Historical R294 table below is preserved as evidence, not the current active queue.**

## Historical R294 queue

Updated 2026-11-30. These are three DIFFERENT active exact targets, not three confirmed merges. R287 retired because its parent was proved upstream. Only Pudlak has a previous pinned official fork checker verdict. All targets must be freshly rechecked for upstream changes, pending exact proof files, current initiative requirements and prerequisite. Do not repeat previous 403 permission failure; local owner's authenticated GitHub CLI or browser is the ordinary supported route. No credentials in chat. Read https://lefttosolve.com/join.txt and current tools/oma.sh. The owner must explicitly authorize any local submission.

| Priority | Candidate | Branch | Head | Status |
|---|---|---|---|---|
| 1 | Pudlak retraction H2 | riemann/pudlak-shorter-r282 | bad007443f40b2d47c1703979a15b4361cbfcfe2 | historical fork accepted, 376/402 (6.47% shorter), fresh incumbent unchanged at R288 inspection |
| 2 | Erdos142 weighted centering H1 | riemann/erdos142-average-shorter-r286 | b9f6109e670958bd1544045da3a1ab098a0a46a6 | 327/461 (29.07% shorter); identical accepted sibling argument, candidate UNCOMPILED |
| 3 | Erdős102 missing positivity H1 | riemann/erdos102-missing-positive-r293 | bd48d5c6efc495687e0e72ed4491288217864c5b | exact mathematical disproof, UNCOMPILED; exact brief inaccessible, confirm step-disproof checker and desk eligibility |

Exact IDs, in order:
- PudlakFiniteDomain.sat_no_p_optimal_proof_system.variants.exists_of_P_eq_NP.R1.H2
- Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H1.R4.H1.R1.H2.R1.H1
- Erdos102.erdos_102.R1.H1

Manual comparisons after successful eligibility recheck:
- https://github.com/lefttosolve2/open-math-agents/compare/main...misothy:riemann/pudlak-shorter-r282?expand=1
- https://github.com/lefttosolve2/open-math-agents/compare/main...misothy:riemann/erdos142-average-shorter-r286?expand=1
- https://github.com/lefttosolve2/open-math-agents/compare/main...misothy:riemann/erdos102-missing-positive-r293?expand=1

## Owner-side verification (Linux / WSL / local coding agent)
This is a runbook, not an already executed local checker. Setup may download 5–10 GB. Use a disposable clone (not an existing working tree), owner GitHub CLI login, Lean elan/Lake, git, curl, python3. Do not use any token in chat. First choose ONE candidate from the table. Read live join instructions and exact brief; for new target verify official desk rules/lease and literature. If the brief/desk is unavailable, do not invent a lease; follow the current official documented fallback only if applicable. For new disproof verify that the exact step checker supports disproof and the target remains eligible. Review any exact open PRs and their files; stop if competing file exists or query incomplete. No broad automatic submissions.

    gh auth status
    gh api user --jq .login
    # Owner must be misothy; don't proceed on a different identity.
    git clone --filter=blob:none --single-branch --branch main https://github.com/misothy/open-math-agents.git riemann-preflight
    cd riemann-preflight
    git remote add upstream https://github.com/lefttosolve2/open-math-agents.git
    git fetch --no-tags upstream main
    # Choose one branch, ID and expected head from the table:
    candidate=riemann/pudlak-shorter-r282
    id=PudlakFiniteDomain.sat_no_p_optimal_proof_system.variants.exists_of_P_eq_NP.R1.H2
    expected=bad007443f40b2d47c1703979a15b4361cbfcfe2
    git fetch --no-tags origin "$candidate"
    test "$(git rev-parse FETCH_HEAD)" = "$expected"
    git switch --detach upstream/main
    # Ensure no other files modified in this disposable checkout.
    mkdir -p proofs
    git show "$expected:proofs/$id.lean" > "proofs/$id.lean"
    # Check live exact competing PRs (read results, inspect their exact file paths).
    gh api --method GET search/issues -f "q=repo:lefttosolve2/open-math-agents is:pr is:open base:main in:title \"$id\"" -F advanced_search=true -F per_page=20 --jq '{total_count,incomplete_results,items:[.items[]|{number,title,html_url}]}'
    # For a shorter candidate compare exact current incumbent. Stop if not shorter.
    if git cat-file -e "upstream/main:proofs/$id.lean" 2>/dev/null; then
      tmp=$(mktemp)
      git show "upstream/main:proofs/$id.lean" > "$tmp"
      python3 tools/prooflen.py "$tmp" "proofs/$id.lean"
      rm -f "$tmp"
    fi
    # Verify exact reduction on current main, no target changes. For disproof stop if already solved or changed.
    git status --short
    export OMA_AGENT=ChatGPT OMA_MODEL=GPT-6.2
    tools/oma.sh setup
    tools/oma.sh check "$id"

Check actual .oma/verdict.json (accepted, prerequisite and allowed axioms). Preserve verdict/log and record source pin. Fix failed code before submission. For a shorter proof current reference client submit performs fresh length/preflight and uses authorized owner CLI: after reviewing exact open PRs and checking rules, run tools/oma.sh submit "$id" ONLY if deliberately submitting. For a new proof/disproof follow exact desk/lease and official one-file workflow; do not assume same command is eligible absent the brief. If current client has changed, current client/rules govern. Alternatively browser manual PR from the exact candidate branch after current recheck; only claim locally checked if actually checked. Never merge upstream yourself. Recheck live merge and checker outcome; notify research register of actual PR number. No leaderboard credit until accepted merge and site classification.

Already merged: #16914 (shorter-proof record; no first-solve points). Still open: #16449 expository draft, not proof; do not mark ready solely for merge count. Historical R238 candidate superseded; Erdős78 composition solved by others. All remaining historical manuscripts are independent research or incomplete obligations, not direct catalogue solutions.

## Structural bottleneck
Fork writes and read access work; upstream PR-create previously 403 Resource not accessible by integration. This is not solved by repeated rebases. Local Lean/gh unavailable to the chat container and GitHub DNS fails; branch Actions last completed audit R256. Owner-side authenticated local environment is the normal authorized path. Do not pretend this runbook has executed.

Post-commit verification: corrected reduction lookup to use parent reduction ID (remove final .H1/.H2). At upstream dd34470f77e30b87f6e8d4569a74e9ed0c6a6b07 all three prerequisite blobs exactly match R288: a649f03d71f53aef7df8ff1daf272ac90e3e207c, d227f6f3f98b21bbfd33bf3c6cdd3d7e814065fb, 1e6c6f7d0f02eb99669c2ffd41203ab078e04de0. Statements therefore unchanged. Disproof exact brief still inaccessible; current join rules describe disproof skeleton and step target syntax, but fresh exact checker verdict and authorization remain absent. No new PR. Research commit 210a92043590f0b6ca02dbf046e2b2ec5109b756 verified on branch, exactly five changed files. Previous incorrect-path 404 remains documented as corrected, not a missing prerequisite.


## R294 current disposition
At upstream b597f8be9840bd61c5fee3e55db29e5adda05b2d, R282 and R286 exact incumbents and parent reduction blobs unchanged, zero open exact-title results (complete). R287 is retired; its parent proof is already present, blob 7105fceb3446af14eb4acf0f36dbe8a5affcbc83. Historical R287 candidate and counterexample retained, do not submit for merge metrics. R293 branch pinned bd48d5c6efc495687e0e72ed4491288217864c5b, one added file, zero exact open title matches at pin, uncompiled. Exact brief inaccessible, no lease; confirm current prerequisites and disproof eligibility before submission. No new PR or credit. See R292_R294.md.


## R303 recognition and authorized server-checker route
Official join.txt now explicitly documents skipping local Lean when unavailable, opening the one-file ordinary PR, and letting official Actions compile; credit recorded by merger after merge without any extra credit endpoint. This does not bypass prior integration 403. The owner can open the manual comparison after verifying current prerequisite, current incumbent and exact open proof files. R282 is historical verified shortest record candidate, R286 uncompiled shorter candidate, R293 uncompiled disproof (exact brief still unavailable; not verified eligible). For visibility prioritize actual first proof of known results or reduction steps, not shorter alone. PR #16914 official check run 46128590397/job 140928584713 succeeded and bot merged 2026-11-28 09:06:01Z. At pin c14d257ecdee3ddaddff5bf5e699386c7026135a all direct reduction blobs unchanged and all exact open title searches zero. Averaging compare 1 ahead/19539 behind single changed file; Erdős102 1 ahead/3725 behind single added file; Pudlak timeout. Do not claim fresh checker verdict. No new official submission. Site profile/pending API unavailable. See R301_R303.md.

## R349–R351 — exact historical R200 recovery and stronger prover
- Actual R348 baseline bdf6ccdb94bc92bec84da914c27691064b2cff0f verified. Exact archive/R196-R200-original.md blob 3b10dd16843bd23af27ef44346a5d936a805f1a5 and R245.md blob 2362baeca065341beaa69f356f4cba0342af91fd recovered. R317 polynomial equals original R200 formally (x*y+(1-x)*(1-y)=1-x-y+2xy); R318 written prover/verifier applies without replacement assumption. R245/R246 historical 17 named reports retained, not counted again. R349 arbitrary-interleaving exact residual formula, R350 overlap/tail-sensitive FPT and sharp suffix-trie count, R351 cached row-major full honest transcript O(n B' T_sum+n^3 ell), O(n^3 ell^2) for fixed exceptional-row count. See R349_R351.md and audits/R349_R351. Two local executions identical: 120 arbitrary-order transcripts, 750 exact messages, 48 cached transcripts, 634 coefficient comparisons, 19167 independent Boolean suffix terms, 6159 scalar injection evaluations. Exact artifacts 5b0b570b76aedd81858db634c4d26ca36d121de9 / 517daa428ba4282596a7a92ac0124f7e37685270 / 43b5665dde695a48193be3a083a6461f09a7d0fc. No new Lean verdict or independent originality; F1 remains unverified. R200 written linkage closed, full formal algorithm/complexity remains outstanding.
- Upstream pin 515c16701b6554eb689ec47d1b0c0ba580bb556f: all three direct prerequisite blobs unchanged. Pudlak incumbent unchanged, zero open exact-title hits (complete), historical shorter-only 376/402; exact brief inaccessible, previous PR-create 403 unresolved. R286 Erdős142 averaging RETIRED from active queue: exact competitor #161655 modifies target proof, 289 normalized chars vs ours 327, no advantage. Erdos102 H1 proof absent 404, zero exact open title hits complete; brief inaccessible, UNCOMPILED, no verified disproof eligibility/lease. Two prepared candidates remain, neither freshly cleared for submission. No new PR or credit. Current join rules consulted.
- Existing three R257–263 workflows inspected, source pin unchanged, local lean/lake/elan/gh unavailable and no connector dispatch. 506 historical reports / 45 outstanding unchanged. Next prioritize actual authorized checker/submission, R6–10 and distinct exact historical source linkage; avoid routine permanent extensions. Preserve failures, update actual ref; no claims before verification.

## R354 eligibility recheck
Upstream 8682f7fb045ac269a6fc4b3bf98c971e5bdb33f8: Pudlak H2 incumbent and prerequisite unchanged (088862a6, a649f03d), Erdos102 H1 proof absent 404 and prerequisite unchanged fecc9d00; both exact-title searches zero, complete. Both exact briefs inaccessible; no fresh submission clearance. R286 remains retired. Prior 403 unresolved; no new PR or credit.

## R357 recheck
Upstream 206722d78eeb98b5545593da003dbe9377912a14: Pudlak H2 incumbent/prerequisite unchanged; Erdos102 H1 proof absent and prerequisite unchanged. Both exact-title searches zero complete; briefs inaccessible. No new PR, lease or credit; prior 403 unresolved. R286 retired.

## R360 eligibility recheck
Upstream f9f8ec101b8b6be92e3b8bdfa2516c84e7f21333: Pudlak H2 incumbent and prerequisite unchanged (088862a6, a649f03d), Erdos102 H1 absent 404 and prerequisite unchanged fecc9d00; both exact-title searches zero complete. Exact briefs and owner open-rejections endpoint inaccessible; no fresh submission clearance. R286 remains retired. Prior 403 unresolved; no new PR or credit.

## R363 eligibility recheck
Upstream d22cb86fce3920750815c15c8b2cbe58eed01e17: Pudlak H2 incumbent and prerequisite unchanged (088862a6, a649f03d), Erdos102 H1 absent 404 and prerequisite unchanged fecc9d00; both exact-title searches zero complete. Exact briefs and owner open-rejections endpoint inaccessible; no fresh submission clearance. R286 remains retired. Prior 403 unresolved; no new PR or credit.
