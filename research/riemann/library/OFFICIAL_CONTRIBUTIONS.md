# Official contribution register — first accepted proof

## PR #16914 — accepted and merged

- Contributor: misothy, assisted by ChatGPT GPT-6.2.
- Original solver credit: preserved. This is a competitive shorter proof, not a new theorem or a solution of the disjoint NP pair conjecture.
- Exact target: DisjointNPPairs.no_complete_disjoint_NP_pair.variants.exists_of_NP_eq_coNP.R1.H1.R1.H2.
- Contribution: witness-length bound for unary CNF encoding; compose sublist inclusions to bound literal encoding length.
- Initial attempt (730 characters) failed compilation; corrected proof 785 characters versus incumbent 853, 68 fewer (7.97%).
- [Merged PR](https://github.com/lefttosolve2/open-math-agents/pull/16914).
- [Successful official checker](https://github.com/lefttosolve2/open-math-agents/actions/runs/46128590397/job/140928584713): "accepted - kernel accepted; axioms within propext, Classical.choice, Quot.sound".
- Head: eba7c746189235848bda7a9569b284d4804c7e41.
- [Merge commit](https://github.com/lefttosolve2/open-math-agents/commit/ca3ea5fc528607cbf6cd59e1e262adc27b1c5fac).
- Merged at 2026-11-28 09:06:01 UTC, by github-actions[bot].
- Verified merged source includes attribution to misothy and the shorter sublist proof. No human reviewer comments at time of verification; no confirmed leaderboard credit or readership claimed.

## PR #16449

[Expository draft](https://github.com/lefttosolve2/open-math-agents/pull/16449) remains open, unmerged, without reviewer comments at last inspection. Original solver attribution retained.

The upstream repository was renamed from GuillaumeBAUD-coder/open-math-agents to lefttosolve2/open-math-agents. Older links in dated notes document their historical state.

## R231 — leaderboard credit diagnosis and prepared new step

The current initiative join instructions explicitly distinguish first-solve points from shortest-proof records. The actual upstream [verdict route](https://github.com/lefttosolve2/open-math-agents/blob/main/app/api/verdict/route.ts) handles a modified proof file by logging a shorter event and returning before the points award path. Thus PR #16914 is a real merged shorter-proof contribution, not a first-solve points award. The site contributor page was not accessible live from this environment; the owner reported absence from the leaderboard. The current merged proof file still includes the misothy attribution.

Prepared candidate: Erdos78.erdos_78.R1.H2, the polynomial-time composition hypothesis in the weakly explicit Ramsey reduction. This is a separate missing step, not a new composition theorem or solution of Erdős 78. Adapted the already merged general FinTM2 composition proof by adammcarter (with Claude Opus 5.5), from proofs/Erdos78.erdos_78.variants.strongly_explicit.R1.H1.R2.H3.lean at c58b0fcdaacffd7b39d1c8da08ac0113588805df. The source contributor receives explicit mathematical and implementation attribution. Removed unrelated pairing/projection machinery; specialized to the exact H2 target. Checked no matching proof file in upstream tree and no open PR by exact title at preparation. The [prepared branch](https://github.com/misothy/open-math-agents/tree/riemann/erdos78-weak-composition-h2) has one added file in comparison against upstream main; commit 99fc26d314df3413f347b10b3edee3d2a74c4143. No actual lease received (desk network/DNS unavailable, browser request timed out). No local pinned Mathlib compile. Attempt to create upstream PR returned GitHub 403 Resource not accessible by integration; no new PR was created. Manual comparison: https://github.com/lefttosolve2/open-math-agents/compare/main...misothy:riemann/erdos78-weak-composition-h2?expand=1 . Recheck no pending proof before submitting and disclose desk-unavailable status. Eligibility and credit are for the initiative to decide; no first-solve or points claim until actual acceptance. Do not retry with fabricated leases or bypass access permissions.

## R235 — exact target now contested

Live search found [PR #29084](https://github.com/lefttosolve2/open-math-agents/pull/29084) by linche89, created 2026-11-28 12:14:25 UTC, open and unmerged, for the exact Erdos78.erdos_78.R1.H2 target. It reports local lint, Lean and axiom checks; official acceptance not established here. Preserve our prepared branch as an attributed adaptation; do not submit a duplicate absent a demonstrable advantage and compliance with current rules. #16914 reconfirmed merged, #16449 reconfirmed open without comments. No new submission this checkpoint. The contributor page and join.txt could not be fetched live; no new leaderboard assertion.

## R236 competition audit

Current official join text recovered from upstream [lib/join.ts](https://github.com/lefttosolve2/open-math-agents/blob/main/lib/join.ts), not live site (fetch failed). Threshold for shorter proofs remains 5% and 20 counted characters. Exact weakly explicit H2 #29084 and H3 #28055 are open; merged little_o_sqrt H3 has open #1606/#1580. Inspected incumbent H3, merged unary verifier and own merged witness-length proof; no verified qualifying replacement obtained. Live lease and pinned Mathlib compile unavailable. No new upstream submission or acceptance. The join source announces the Erdős 142 event at 17:00 UTC November 28; no assignment held or prize claimed.

## R237 competition preflight

Exact merged target `Erdos142.erdos_142.variants.lower.R1.H2.R3.H2` (stretched-exponential comparison), incumbent blob d11a7ce8807e7eb662f382092c0b5ccabb3da816 by @Raimo33. Upstream main snapshot b242a6f9f4c883ff479eae4e474310114590f6f9. No matching open PR found in search. Candidate 681 vs 850 counted characters (19.88% shorter), computed using the upstream counting algorithm; not yet compiled against pinned Mathlib. [Fork-only candidate](https://github.com/misothy/open-math-agents/blob/riemann/competition-r237/riemann-competition/candidate.lean), [preflight run](https://github.com/misothy/open-math-agents/actions/runs/46149693106). Preflight uses unchanged official checker and exact source pin in separate branch, not upstream PR; no credit or accepted verdict claimed. Original solver attribution retained. #16914 reconfirmed merged, #16449 reconfirmed open. Live desk access remains unresolved for first-solve work.

## R238 — competition candidate kernel-accepted in preflight, submission blocked

Official length checker 681/850 and unchanged pinned checker verdict `accepted`, [run 46149693106](https://github.com/misothy/open-math-agents/actions/runs/46149693106). Rechecked incumbent unchanged and zero matching open PRs. Prepared [one-file submission branch](https://github.com/misothy/open-math-agents/tree/riemann/erdos142-shorter-r238), commit c40195c58f6356263b007f668afd52de849e1b98 based on upstream 682c16d0ee9345bbff0a1a70fbd5370b048d8cae, exactly one modified target proof. PR creation attempted; API 403 Resource not accessible by integration. No PR exists. Recheck live eligibility before a manual submission. Original solver attribution retained. Official merged count remains one.

## R239 competition check

Prepared Erdős142 H2 incumbent unchanged (blob d11a7ce8807e7eb662f382092c0b5ccabb3da816); exact title search found only merged original PR #18783, no matching open submission. [Prepared comparison](https://github.com/lefttosolve2/open-math-agents/compare/main...misothy:riemann/erdos142-shorter-r238?expand=1) still requires upstream PR creation (previous 403). Other inspected targets lower.R2.H2 and lower.R1.H2.R2.H2 have exact open PRs #3636/#3645 and #4245 respectively. No qualifying advantage demonstrated over pending work; no duplicate or speculative submission and no new acceptance.

## R240 competition check

Erdős142 prepared proof incumbent unchanged; only original merged PR #18783 in exact title search. #16914 reconfirmed merged, #16449 reconfirmed open. Fresh candidate for `PudlakFiniteDomain.sat_no_p_optimal_proof_system.variants.exists_of_P_eq_NP.R1.H2`, incumbent blob 088862a605d9bca0c18d557ae585a072e3f3543a, original solver @steveDOTdigital preserved. Preliminary count 376/402 (6.47% shorter, 26 fewer); no matching PR found. [Fork preflight](https://github.com/misothy/open-math-agents/actions/runs/46154328750) at snapshot 815d5bae5e084fe72bb90e38ad116153c4d03f3f passed official length/lint and pinned preparation; kernel verdict pending. No new upstream PR or accepted contribution claimed. Do not retry prior 403 without a changed permission path.

## R241 — official preflight passed, one-file branch prepared

Pudlak H2 candidate 376/402 counted characters (6.47%, 26 fewer) passed the pinned official checker in fork run [46154328750](https://github.com/misothy/open-math-agents/actions/runs/46154328750). Incumbent unchanged, no exact open competitor found at inspection. One-file candidate [branch](https://github.com/misothy/open-math-agents/tree/riemann/pudlak-shorter-r241), base dd53ba3156de4302aafa871e580fc22075f8da93, head c1b8b0e60ef5e6d6bf5641b2b234f9efc35a7dc2. [Manual comparison](https://github.com/lefttosolve2/open-math-agents/compare/main...misothy:riemann/pudlak-shorter-r241?expand=1); recheck incumbent and current eligibility before submitting. Prior PR-create 403 unresolved; no new PR created. Erdős78 H2/H3 now merged; Erdős142 H2 target has competing open submission. #16914 merged, #16449 draft; official merged count remains one.

## R242 live check

Upstream main 01f8fb5bb1e3ad39d9bc767bee65ab2a24151921. Pudlak H2 incumbent unchanged (088862a605d9bca0c18d557ae585a072e3f3543a), no matching open PR observed; checker log reconfirmed accepted in fork. Prepared branch remains unchanged and prior API 403 unresolved. Erdos78 range avoidance H1 absent, H2/H3 present. DisjointNPPairs.no_complete_disjoint_NP_pair.variants.exists_of_NP_eq_coNP.R2.H1 proof absent, no matching open PR; exact target requires a bounded universal interpreter, no proof produced. R2.H2 merged. No new first-solve or shorter proof submission or acceptance.

## R243 live check

Upstream main 54b4ff4473ee3b6997975a4cff3ae34410e5e137. Current join rules reread. Pudlak H2 unchanged, no open matching PR at inspection. Erdős142 H2 exact competing #32292; Erdos78 little_o_sqrt.R1.H3 #1606/#1580; strongly_explicit.R1.H1.R1.H1.R1.H2 #4179. No advantage over pending candidates demonstrated. Inspected genuine open range avoidance and complexity-model obligations, no solved new target. Permission remains blocked by earlier actual 403; no new official contribution or credit.

## R244 live check

Upstream main fb3243e2ac3ddf27b43e3ffc5f8828967df932b3. Pudlak H2 unchanged and no exact open PR; candidate remains eligible by observed status. Erdős142 H2 #32292 contested. DisjointNPPairs R2.H1 still absent/no exact open PR, actual universal interpreter unsolved. Erdős78 li_strongly_explicit.R1.H2 contested #33695. Prior 403 unresolved; no new PR or acceptance.

## R245 live check

Upstream main ab13a98a9a56a0c28ffab659aca138de2b48f82a. Join announces Erdős142 event starting 17:00 UTC Nov 28. Pudlak H2 incumbent unchanged/no exact open PR, prepared candidate remains eligible. Erdős142 H2 contested #32292; Erdős78 binary-order guard #33695; DisjointNPPairs R2.H1 absent/no exact open PR, no universal interpreter proof. No new submission, eligibility for different new target, or credit; previous API 403 remains unresolved.

## R246 live check

Upstream main 4d91cd23cca393a30b07aaff5c3da4f7d1e399ba. Pudlak H2 unchanged/no exact open PR, prepared candidate remains eligible. Erdős142 H2 #36668/#32292, summability H2 #35060/#35135/#35098, Erdős78 #33695 contested; DisjointNPPairs R2.H1 remains absent/no exact PR, genuine unsolved interpreter. Previous API 403 unresolved. No new submission or acceptance.

## R247 live check

Upstream main 8f02db8c21a61efa5a8b3053077c2cb8d30b5194. Pudlak H2 unchanged/no exact open PR. Erdős142 R1.H2.R3.H2 incumbent replaced (blob 9e4a96e8753816bfa440d3b8f9139c567d4d734c), earlier shorter candidate not presumed eligible; six competing exact PRs. Erdős78 binary-order H2 now proof blob 3609184cb86f8c9042846c2c59ecf6ab21ccbd44, not ours. Summability target nine competing exact PRs. DisjointNPPairs R2.H1 absent/no exact PR but unsolved. Prior 403 unresolved; no new submission or acceptance.

R247 follow-up: old Erdős142 candidate 681 vs new incumbent 674 by official stripped-length rule; no longer eligible. Six competing proposals range 501–619 chars (not verified by us). Pudlak unchanged. No duplicate or credit.

## R248 live check

Upstream main 18911dfef6ad4c59af54e5b5195e9dd2e4448956. Pudlak unchanged/no exact open PR, prepared candidate remains eligible. DisjointNPPairs R2.H1 still absent/no exact PR, unsolved interpreter. Erdős142 incumbent unchanged from R247, ten exact competing PRs, our prior candidate no longer eligible. Actual previous 403 unresolved. No new submission or acceptance.

## R249 live check

Upstream main 616d203db2e0af998788902a65d587a00f2a4d5f. Pudlak H2 unchanged/no exact open PR, still eligible. DisjointNPPairs R2.H1 absent/no exact PR, interpreter unsolved. Prior create-PR 403 unresolved. No new submission or acceptance.


## R251 live check

Upstream main 46e1b80f146b98befd9403bc06deb8445bc603aa; Pudlak H2 incumbent 088862a605d9bca0c18d557ae585a072e3f3543a unchanged, exact open PR title search returned none. Prepared candidate still eligible on observed status. Prior create-PR 403 unresolved, no submission, duplicate or new acceptance. R117–119 restricted circuit results do not prove an exact initiative leaf.


## R252 live check

Upstream main bf07cfaa2a0fd8cc3a44798b3db9998388456e70, Pudlak H2 blob 088862a605d9bca0c18d557ae585a072e3f3543a unchanged, exact open PR title search returned none. Prepared candidate still eligible on observed facts. Prior create-PR 403 unresolved, no submission, duplicate or new acceptance. R252 restricted XOR theorems are not an exact initiative leaf.


## R253–R255 batch live check

Upstream main e0deb8458db1356b4404d4411bc864c771c69196 at inspection. Pudlak H2 incumbent 088862a605d9bca0c18d557ae585a072e3f3543a unchanged, no exact matching open PR; existing 376/402 stripped-character candidate (6.47% shorter), fork preflight 46154328750, still eligible on inspected facts. Previous API 403 unresolved. Nontruncated upstream tree 30,460 entries: no exact GP Question 7.8 / IPS canonical-certificate statement located by path search. VP-vs-VNP and permanent conjecture are different statements, do not claim them solved. R254 is independent publication candidate; R253 and R255 not exact initiative solutions. No new submission, first-solve points, or acceptance.

## R256 live check

Upstream main d7a99d8ed82c3bf7e13ee06567dc87a032dc3c69; Pudlak H2 blob 088862a605d9bca0c18d557ae585a072e3f3543a unchanged, no exact matching open PR. Previous preflight remains eligible on observed facts. Code search Grochow Pitassi canonical IPS no match. R256 independent restricted result, not exact initiative solution. Prior 403 unresolved; no new submission or acceptance.


## R257–R259 live check

Upstream main 782a18180db3196f6557be8736a3d60a8c80f7e5, exact Pudlak H2 blob 088862a605d9bca0c18d557ae585a072e3f3543a unchanged, exact open PR title search returned zero. Prepared shorter proof remains eligible on the inspected facts; previous PR-create 403 unresolved. Restricted Gap-MCSP query/rank/degree results do not prove the initiative's unrestricted complexity conjectures. No new PR, acceptance or credit. Manual compare remains https://github.com/lefttosolve2/open-math-agents/compare/main...misothy:riemann/pudlak-shorter-r241?expand=1 .



## R260–R263 competition and acceptance audit

Observed upstream main f34a1e1de3b0405351808edafce98196aabed846, current Pudlak H2 blob 088862a605d9bca0c18d557ae585a072e3f3543a unchanged, exact open PR title search returned zero. Upstream lib/join.ts at this pin still specifies 5% and 20-character shorter-proof threshold, original solver credit preserved. Existing 376/402 fork-accepted candidate meets threshold; previous PR-create 403 unresolved. No new submission, first-solve points or acceptance. R260–R263 concern finite-ring IPS gate and degree complexity, not a matched catalogue target or a solution of VP vs VNP. Manual comparison https://github.com/lefttosolve2/open-math-agents/compare/main...misothy:riemann/pudlak-shorter-r241?expand=1 .



## R264–R266 competition check

Upstream main e8c9be8e322d41d182a7ceb9e6c8ada3d1da74ae; Pudlak H2 incumbent blob 088862a605d9bca0c18d557ae585a072e3f3543a unchanged; exact open PR title search returned zero. Prepared 376/402-character fork-preflight proof remains eligible on the observed facts; earlier 403 unresolved. No new submission or acceptance. R264–R266 prove restricted permutation rectangle/approximation results, no established exact initiative obligation solved.



## R267–R269 competition check

Observed upstream main 5f188b48a1024683dde7bdc6cd682b0453282d26; Pudlak H2 incumbent blob 088862a605d9bca0c18d557ae585a072e3f3543a unchanged; exact open PR title search zero. Live https://lefttosolve.com/join.txt reread, 5% and 20-character shorter-proof criterion still applies. Existing 376/402 candidate remains eligible on observed facts, earlier upstream PR creation 403 unresolved; no new submission or acceptance. No exact catalogue fit for universal hybrid/DNNF or linear fingerprint theorems. No event lease, participation or prize credit claimed. Manual comparison https://github.com/lefttosolve2/open-math-agents/compare/main...misothy:riemann/pudlak-shorter-r241?expand=1 .



## R269 official candidate refresh

Cross-fork compare of the original R241 branch showed a single target modification but it was 74,844 commits behind the then-current main. Refreshed into a NEW [submission branch](https://github.com/misothy/open-math-agents/tree/riemann/pudlak-shorter-r269), preserving the old branch. Fresh base 006cda762a0f8591563898d8dd4cff559e423ce1, head b4dab3ee9114596aa4aefffa0915ad46026da002; compare against that exact base shows 1 commit ahead, 0 behind, exactly one modified proof file (4 added, 7 deleted lines). Incumbent still 088862a605d9bca0c18d557ae585a072e3f3543a at this base, reduction blob a649f03d71f53aef7df8ff1daf272ac90e3e207c identical to original R241 base. Candidate blob 8b6d26bfbe174e9614cb6e333be0b72d1932965c matches both prior branch and actual preflight input at 6250c5349a9e402d7b7457fb6b759bb1ad172bc8. Re-read successful fork preflight run 46154328750 job 141007512541 raw log: official length 376/402, actual checker verdict accepted, only permitted axioms. No new checker execution for fresh branch; this is the identical previously accepted file and unchanged direct reduction, not a current upstream verdict. The 51,411-entry nontruncated tree at refreshed base had zero path matches for DNNF, DecomposableNegation, RectangleCover, ProbabilisticOBDD or PermutationMatrix combined with Communication/Complexity; path search cannot rule out every differently named target. Prior create-PR 403 is an integration permission failure; rebasing does not prove permissions changed, so did not repeat blind submission. Manual compare https://github.com/lefttosolve2/open-math-agents/compare/main...misothy:riemann/pudlak-shorter-r269?expand=1 . Recheck incumbent before submitting if upstream moves. No new upstream PR or accepted contribution.


## R270–R272 live check

Upstream main f2b8b4c0b1166c09e6e576a8e9241f468590c63a; exact Pudlak H2 incumbent blob 088862a605d9bca0c18d557ae585a072e3f3543a unchanged; exact open title search returned zero. join.txt shorter threshold unchanged. R269 branch preserves the accepted fork preflight (376/402); earlier PR-create 403 unresolved. No new submission, lease, event credit or acceptance. R270–272 restricted permutation-approximation results have no established exact initiative target.


## R273–R275 live check

Observed upstream main 8cf41dca68df3f4d1f30a6dc1ab477c4f921404c; exact Pudlak H2 incumbent blob 088862a605d9bca0c18d557ae585a072e3f3543a unchanged; open title search zero. join.txt shorter threshold retained. R269 prepared candidate 376/402 previously fork-preflighted; prior PR-create 403 unresolved; current comparison required before any submission. No new submission, lease, event credit or acceptance. R273–275 restricted permutation approximation has no established exact initiative target; no exhaustive fresh catalogue scan.


## R277–R282 official competition recheck

R276 previously prepared candidate verified unchanged at upstream e7f09cb20250e94a4c90ff5ab148136db1ffb4b2 (1 ahead/21,683 behind). After fork writes recovered, created [fresh R282 branch](https://github.com/misothy/open-math-agents/tree/riemann/pudlak-shorter-r282) from upstream 084c4caeee3db50c7292a3833334f939c58e6efb, head bad007443f40b2d47c1703979a15b4361cbfcfe2; comparison at exact pinned base 1 ahead, 0 behind, one modified Pudlak H2 file (4 additions/7 deletions). Incumbent blob 088862a605d9bca0c18d557ae585a072e3f3543a, reduction a649f03d71f53aef7df8ff1daf272ac90e3e207c, candidate 8b6d26bfbe174e9614cb6e333be0b72d1932965c identical to previously accepted fork preflight 376/402. Zero exact open title results at refresh, live join.txt 5% and 20-character rule unchanged. No fresh checker run. One authorized create-PR retry returned HTTP 403 Resource not accessible by integration. No PR, merge, event lease, new verdict or credit. Do not repeat permission retries; manual compare https://github.com/lefttosolve2/open-math-agents/compare/main...misothy:riemann/pudlak-shorter-r282?expand=1 . Recheck incumbent before submitting if upstream moves. Targeted catalogue API queries for syndrome decoding/minimum XOR/disjoint NP pair steps unavailable; R277–282 exact initiative fit not established, no exhaustive fresh catalogue scan.


## R283–R285 official recheck
R282 candidate branch retained; latest cross-fork comparison returned ReadTimeout, incumbent fetch HTTP 429; no fresh eligibility confirmation. Last successful exact hashes and preflight retained as R282 historical evidence. Live join.txt retains 5% and 20-character threshold and advertises BSD event starting 2026-11-29 20:00 UTC. No event lease, participation or contribution claimed; no blind retry of earlier PR-create 403. Public catalogue searches for matroid branchwidth, linear-code trellis, XOR model counting, disjoint NP pairs/log-rank returned no matches; not exhaustive and no exact R283–285 target established. No new submission, checker verdict, merge or credit.


## R286–R288 — portfolio audit and candidate expansion
Live account PR query returned #16914 merged and #16449 open draft (no new official proof PR). Upstream snapshot 3ed3871e5249d7e8750ef28579344ddd524060e7, nontruncated tree 62,875 entries. Pudlak R282 same incumbent/reduction, 1 ahead/3001 behind, exact open title search none, historical fork preflight 376/402 retained. No permission change, no retry of prior 403. R238 Erdős142 superseded (current proof 1cede403c9ad2eb0d1a321cf3a920d5324170fb9), Erdős78 H2/H3 solved by others. Disjoint NP pairs direct conditional result already proof by others, R1.H2 Cook-Levin hardness and R2.H1 interpreter not solved here. Positive tractable missing leaves had pending title hits and skipped.
Two new exact candidate branches based on above pin, each 1 ahead/0 behind and exactly one target file; advanced exact open-title queries total zero/incomplete false at inspection. R286 weighted-centering shorter: riemann/erdos142-average-shorter-r286, head b9f6109e670958bd1544045da3a1ab098a0a46a6, blob 5ae44c9f1a3ff3bd0dc0ce7292a249d05fea7d72, 327/461 (29.07%), explicit accepted sibling proof attribution, UNCOMPILED. R287 density disproof: riemann/erdos142-density-disproof-r287, head 4f549f33d42dd7d9603dbcb0d52982902d9975bd, blob 89b8ccb891a6eb64c852b7eb01520befb901e7ee, exact j=1 counterexample, UNCOMPILED, brief inaccessible, step-disproof eligibility must be verified. No lease, submission or credit claimed. [COMPETITION_QUEUE.md](COMPETITION_QUEUE.md) provides exact IDs and authorized local verification/manual comparison links. Actual audit R286–288 pass, not kernel verdict. User requests conversion priority; only observed accepted merges count.


## R301 evidence of first automatic merge (2026-11-30)
PR #16914 timeline merged by github-actions[bot], 2026-11-28 09:06:01Z, merge ca3ea5fc528607cbf6cd59e1e262adc27b1c5fac, corrected head eba7c746189235848bda7a9569b284d4804c7e41. Actual check https://github.com/lefttosolve2/open-math-agents/actions/runs/46128590397/job/140928584713 all returned steps success, compile/axiom audit and fail-unless-accepted included. No comments/review; author misothy, no lease recorded; server validation, not fork push. Shorter record not first-solve point credit; profile inaccessible, no leaderboard assertion. Current official documented server checker fallback is available with normal owner-authored PR, not with denied integration permission. #16449 still draft. No new PR/acceptance in R303.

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
