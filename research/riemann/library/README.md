# Project Riemann — Misothy research library

Independent AI-assisted mathematics research under GitHub identity **misothy**. This branch is a public research record, not a proof of P vs NP. Project names are not established eponyms. Original historical work R1–200 is retained separately from later refinements.

**R243 status (2026-11-28):** 195/200 original rounds located; 298 cumulative named Lean audit reports (not independent theorems); one accepted official shorter proof; no independently confirmed original publications. [Latest successful regression](https://github.com/misothy/open-math-agents/actions/runs/46162895804). [Execution policy](RESEARCH_EXECUTION_POLICY.md) · [Publication checklist](PUBLICATION_PRIORITY.md) · [Historical backlog](R001-R200_Verification_Backlog.md) · [Initiative crosswalk](R001-R200_INITIATIVE_CROSSWALK.md) · [Citation metadata](CITATION.cff).

## Main research packages

| Original / refinement | Manuscript | Status |
|---|---|---|
| R50–51, R203–205, R216–219: rigidity and proof preservation | [R218](R218.md), [R219](R219.md) | Core semantics and proof budgets verified; remaining graph/complexity and novelty gates |
| R55: certified lemma selection | [R213–214](R213-R214.md) | Reduction and certificates verified; complexity transfer and external originality outstanding |
| R68–69: OBDD intersection and oracle bounds | [R220](R220.md), [R223](R223.md), [R224](R224.md), [R226](R226.md), [R227](R227.md) | Core semantic algorithms and joint natural-weight recurrence verified under explicit alignment; size linkage and novelty outstanding |
| R157–159: permutation communication rank and separators | [R228](R228.md), [R229](R229.md) | Basis and separator certificates verified; graph/cardinality steps written; known structural prior art |
| R184–185: block modular weights and covering | [R230](R230.md), [R231](R231.md) | Weighted enumeration and tensor-grid core verified; R185 conditional on F2 |
| R194: live-context normalization | [R232](R232.md), [R233](R233.md) | Recursive semantics verified; explicit DAG emitter tested; exact gate count written |
| R196–197, R206–207: soundness and rigidity | [R206](R206.md), [R207](R207.md), [R234](R234.md), [R236](R236.md) | Uniform adaptive tree bounds and extremizers plus adaptive biased-tree frontier inequalities verified; concrete protocol linkage and originality outstanding |
| R198–200: prover complexity and numerical/symbolic distinction | [R235](R235.md) | Exact literal suffix collapse verified; formal polynomial/complexity transfer outstanding; F1 conditional |

## Official initiative

[Official contribution register](OFFICIAL_CONTRIBUTIONS.md) is authoritative for status. [PR #16914](https://github.com/lefttosolve2/open-math-agents/pull/16914) merged on 2026-11-28 at 09:06:01 UTC: corrected 785-character proof versus incumbent 853 (7.97% shorter), accepted by official checker. Original solver attribution retained. Shorter-proof records and first-solve points are separate. [Expository PR #16449](https://github.com/lefttosolve2/open-math-agents/pull/16449) remains open, unmerged. The prepared Erdős 78 H2 adaptation is preserved; H2 and H3 now have merged proofs. No duplicate submitted. No confirmed leaderboard credit, human review or scientific acceptance claimed.

## Reproduction and scientific standards

Lean 4.19.0, Std-only independent library. In this directory run lake build, then lake env lean on the desired R*.lean file, building imported local modules as required. The exact ordered commands and named axiom reports are in [.github/workflows/riemann-r202.yml](../../../.github/workflows/riemann-r202.yml). The full source/config regression checks only propext, Classical.choice and Quot.sound; documentation-only pushes do not trigger it. A passing proof certifies only its actual proposition, not the larger informal theorem. Finite tests are not general proofs. Prior-work overlap and conditional premises are recorded in each manuscript. Review requests focus on the exact statements and missing hypotheses, not endorsement.

Suggested citation: misothy, Project Riemann research note Rxxx, 2026-11-28, exact Git commit and manuscript link; AI-assisted research with ChatGPT GPT-6.2. No DOI or peer-review status claimed. Earlier README versions remain in Git history.

[R237 consolidated review manuscript](R237.md): full written adaptive affine frontier and uniqueness with separate verified local message and global weighted-tree certificates. Independent review outstanding.

[R238](R238.md): exact rational optimal-schedule uniqueness verified. Erdős142 H2 candidate passes official pinned checker in fork preflight (681 vs 850); upstream PR creation blocked by 403. No second accepted contribution claimed.

[R239 consolidated R68–69 manuscript](R239.md): grouped last-reset partition and cached ordered-product certificates verified; a written and independently tested dynamic matrix sweep improves the fixed-width O(m^2 d) arithmetic bound to O(m d^3 log(m+1)). No new upstream acceptance; prepared Erdős142 candidate still blocked by PR permission.

[R240](R240.md): actual finite matrix and padded cache joint-count linkage, exact balanced leaf replacement and cost verified. Remaining alignment/enumeration and full arithmetic circuit obligations explicit. New 376/402-character optimal-proof-system candidate in fork preflight; no upstream acceptance claimed.

[R241](R241.md): compact rigidity and exact proof-budget preservation kernel-certified; written treewidth sandwich, sharp fixed-tag minimax retention and proof-preserving CNF compiler; three independent test scripts. Pudlak shorter proof passed official fork checker; one-file submission branch prepared, no new upstream acceptance.

[R242](R242.md): exact coding equivalence, projective q+1 and long-tag sharp cases, compact binary-selector/Horner CNF compiler. 1,904,640 global shifts checked. all ten Mathlib declarations passed the fourth audit (46165184117). No additional official acceptance.

[R243](R243.md): actual affine error game, explicit optimal prover and real-valued adaptive rigidity/frontier formalization candidate. New written quantitative stability theorem, 88,324 direct state-claim checks and 6,893 reached stability nodes. R243 second audit found three elaboration issues; corrected 25-declaration third audit pending. R242 full audit closed.

[R244](R244.md): R243 full audit passed (323 cumulative). New signed affine width-two expansion and multi-order Gray-code cached counting with d-dimensional matrices over arbitrary commutative rings; 784 independent exact comparisons passed. First R244 audit found three elaboration errors, corrected and expanded to sixteen reports including actual weighted joint DP; replacement audit pending.

[R245](R245.md): R244 all sixteen reports passed (339 cumulative). R200 actual MvPolynomial witness identity and weighted one-hot collapse submitted to pinned Mathlib; written two-sparse all-prefix honest-prover evaluator, bounded-treewidth extension and conditional R198 bounded-error strategy compression. Executed 3,648 matching and 1,901 prefix/initial comparisons, plus exact sampling tests. No new upstream acceptance.

R245 first audit eight clean individual reports; corrected two syntax issues and added arbitrary-prefix label expansion and formal one-hot coefficient recovery (17 intended targets, second audit 46168731201 pending). Additional 400 arbitrary-prefix and 1,440 coefficient-recovery checks executed.

[R246](R246.md): R245 all 17 passed, 356 cumulative. New factored shared arithmetic DAG normalization reduces R233 product overhead to at most 4T, with exact domain-closure vertex formula and actual gate-level audit over prime/composite rings (413 cases, 50,481 assignment checks). Thirteen intended Mathlib reports pending.

R246 first audit twelve permitted individual reports; corrected one subtype-sum elaboration and expanded to sixteen targets (second audit 46169730056 pending). Targeted all-subset sharing family proves own-gate cost drops from (k/2+2)4^k to 3*3^k-2*2^k, complete explicit k=7 DAG 108,952 to 18,929 vertices. Seven further cases, 254 exhaustive assignment checks.

[R247](R247.md): R246 all sixteen passed, 372 cumulative. Actual real canonical schedule/local TV/recursive transcript bound formalization candidate. New stronger written depth-resolved coefficient and sharp maximum-rigidity endpoint theorem, 1764 exact tree-rigidity checks including 36 sharp witnesses. Fifteen intended reports pending.

R247 first audit six clean individual reports; corrected notation collisions and finite sum annotation, second run 46174771747 pending. Exact audit hashes confirmed. Erdős142 R238 candidate now ineligible (681 vs new 674); six competing shorter proposals observed.

R247 second audit 11 clean individual reports (actual attaining schedule and transcript hybrid included); two midpoint rewrites repaired. Added closed coefficient and endpoint certificates, third audit 46175037870 now 19 intended declarations. Full verdict pending.

[R248](R248.md): actual multilinear suffix sum and two-way ordinary message/error-plan correspondence; exact stopping antichain and randomized rejection/deviation frontier, compact LP and breakpoint bound (written). Executed 720 plan/roundtrip comparisons, 89,100 local transitions, 1,356 entire frontier comparisons and 25,821 dual checks. Two independent Mathlib workflows pending. R247 repair underway; no new official acceptance.

R248 slope-merge convex hull emitter independently tested against 1,360 enumerated hulls plus 56 larger trees; 120 mixture/hazard tests. Initial protocol and frontier audits failed on universe/eta/if and reserved-token issues, corrected and rerunning; R247 remaining midpoint if_true issue corrected. Full verdicts pending.

[R249](R249.md): all 41 outstanding R247/R248 reports passed (413 cumulative). New exact first-hit coverage of the rigidity line, gap bound and maximum-rigidity full-frontier non-identifiability of soundness. 1,568 exact tree checks, 1,415 antichain comparisons, 16 explicit pairs. Eleven intended R249 declarations pending. [Consolidated self-contained publication candidate](AdaptiveSumcheck_Publication_Candidate.md) with precise verification scope, reproduction commands and independent review checklist.

R249 first audit nine of eleven clean individual reports (first-hit attainment, gap and endpoint linearity included); missing child depth corrected, second audit 46176907276 pending. Exact audit blobs confirmed. Cumulative 413 completed reports.

R249 corrected run [46176907276](https://github.com/misothy/open-math-agents/actions/runs/46176907276/job/141077556860) fully passed all eleven reports. Cumulative full-workflow count 424.

[R250](R250.md): historical R55 strengthened to exact cost-preserving monotone-circuit equivalence and W[P]-completeness of certified positive-unit selection even for already-UNSAT width-three occurrence-three CNFs with one-step individually RUP certificates. 2,566 circuits, 35,842 selections and matching inverse checks, 9,321 RUP and certificate checks each, plus 4,016 generic inverse cases. Classical UP/monotone circuit correspondence attributed to 2009 prior work; specialized reduction originality unconfirmed. Seven Lean network reports submitted, not yet counted; bounded occurrence compiler and parameterized class transfer are written. Pudlak candidate unchanged; no new official acceptance.


R250 corrected run [46190628268](https://github.com/misothy/open-math-agents/actions/runs/46190628268/job/141120352520) passed all seven reports (431 cumulative).

[R251](R251.md): original R117–119 recovered and strengthened. Exact cancellation-free binary XOR gate optimum for every projection-regular code-incidence matrix via subset DP, size-only polynomial-graph DP and quadratic closed form; actual symbolic F4 Fourier linkage and deterministic partial-label compiler with improved logarithmic-depth size bound. 13 polynomial families, 460 code generators, 7,407 Fourier forms, 409 label samples independently audited. [R251 six-declaration tree certificate](https://github.com/misothy/open-math-agents/actions/runs/46190774307/job/141120814569) passed; 437 cumulative. Full incidence/fiber linkage and hash compiler written; originality review outstanding. No new official acceptance.


[R252](R252.md): exact weighted size/depth and arrival-time frontier for projection-regular incidence codes, necessary and sufficient optimum gate-sharing saturation, and three-coordinate binary matching formula beyond regularity with strict counterexamples. Exact audits: 460 regular-code families, 940 feasible and 1,181 infeasible deadlines, 255 arbitrary binary word sets, 320 heterogeneous/duplicate-gate circuits. [First eight-declaration incidence charging audit](https://github.com/misothy/open-math-agents/actions/runs/46195217298/job/141134766029) passed; 445 cumulative. Eight additional codeword/deadline bridge reports pending; upper emitter, full DAG extraction, matching and deficit theorem written. No new official acceptance or independent novelty confirmation.


## R253–R255 three-iteration batch

R252 bridge [46195582750/job 141135898114](https://github.com/misothy/open-math-agents/actions/runs/46195582750/job/141135898114) passed all eight reports (453 cumulative). Recovered R131–145. [R253](R253.md) shared DAG linear-size IPS conversion (explicit 3s+ + 5sx + axiom DAG, all rings); [eight-declaration corrected audit](https://github.com/misothy/open-math-agents/actions/runs/46199498974/job/141148270288) passed, 461 cumulative. [R254](R254.md) self-contained review manuscript: direct permanent p-projection of GP first-falsified canonical certificate of width-three occurrence-seven trivially contradictory CNFs, char !=2; addresses existence aspect of GP Question 7.8, no class separation, novelty unconfirmed. Actual CNF/coefficients audited; corrected ten-declaration workflow submitted. [R255](R255.md) exact affine projection criterion and optimal adaptive stopping law, obstruction Theta(T 2^-T); nine reports submitted, actual rank-prefix and rational audit. No new official merge; Pudlak unchanged/eligible, prior 403 unresolved. See [batch release assessment](R253_R255_Release_Assessment.md).

R254 corrected [ten-declaration audit](https://github.com/misothy/open-math-agents/actions/runs/46200102261/job/141150141162) passed, cumulative 471. R255 retry [46200425131](https://github.com/misothy/open-math-agents/actions/runs/46200425131) pending after four script repairs; no count yet.

Second R255 run [46200425131/job 141151139235](https://github.com/misothy/open-math-agents/actions/runs/46200425131/job/141151139235): eight of nine clean reports, including affine_projection_iff, plan_le, full_attain and fixed_gap; only terminal_value failed. Third source 63637fc9af2caf018c4b74731759090c3c4413a9 explicitly supplies the inverse cancellation, [run 46200621136](https://github.com/misothy/open-math-agents/actions/runs/46200621136) submitted, in progress. No new full-run count until successful complete audit.

R255 corrected [nine-declaration audit](https://github.com/misothy/open-math-agents/actions/runs/46200621136/job/141151753957) passed, 480 cumulative.

[R256](R256.md): important prior-art correction: Hrubes 2015 Theorem 1 already implies GP 7.8 odd-characteristic existence via the opposite-unit wrapper. R254 not a first-answer claim. New restricted note: width-two occurrence-three signed balanced cycles and direct DS projection over |K|>2, F2 circuit-size hardness and conditional p/c-reduction barrier, occurrence-two VP upper bound via path/cycle weighted DP. Three actual compiler audits plus independent transfer-vs-enumeration audit passed. Corrected 26-declaration list-CNF / signed-cycle audit submitted, no new count until success. No official acceptance.


## Final R256 kernel verdict

[Corrected run 46202859453/job 141158783353](https://github.com/misothy/open-math-agents/actions/runs/46202859453/job/141158783353) completed success, source 588510619f3da14cab20a2a998e74b173f5c050c. All 26 named axiom reports directly inspected, only permitted propext, Classical.choice, Quot.sound. Includes actual list-CNF first-falsification/unit coefficient, exact paired projection and signed implication cycle equivalence. Cumulative 506 completed reports (480+26), not a count of independent theorems. Full specific signed DS compiler-to-enumerator bridge and occurrence-two graph/transfer theorem, VNP class transfer and F2 barrier remain written and audited, not end-to-end kernel-certified. No novelty or external acceptance claim.

## R257–R259 written research batch (verification outstanding)

[R257–R259](R257_R259.md) recovers R186–190: simultaneous tight deterministic-query/rank/exact-degree deficits, one-sided randomized adaptive linear-query obstruction with exact syndrome-volume inequality, and hash-table pointwise domination yielding improved adaptive two-sided bit-query lower bound Omega(max(N/s2,s1)). Classical synthesis, local PRG and tabulation prior art acknowledged; no independent novelty or unrestricted circuit bound. Actual finite audit passed; full kernel verification outstanding, cumulative verified report count remains 506. Official Pudlak candidate unchanged; no new submission or acceptance.


R257–R259 [formal source](../query/R257_R259.lean) staged at 78d4c7d82ad09d8ac6356fa0afc368258ed36851, fifteen requested declarations; dedicated pinned workflow committed but no matching run observed yet. Cumulative verified reports remain 506. The exact R186–190 original is preserved in archive/R186-R190-original.md. The latest written checkpoint is R259; latest fully closed kernel-report checkpoint is R256.



## R260–R263 (three iterations plus dedicated refinement)

[R260–R262](R260_R262.md) recovers R146–155 and proves additive-linear finite-field common-zero indicator certificate transformation, nilpotent quotient lifting with logarithmic overhead, CRT composition and matching proof gate lower bound. [R263](R263.md) strengthens to exact minimum degree D+1 over every Z/p^kZ and tight Theta(n) linear-in-Y versus Theta(log k) arbitrary certificate gates (excluding axiom DAG). Formal symbolic audits passed: 225 finite-field cases, 240 prime-power lift cases, 80 CRT cases, 224 reciprocal degree families, and 256 further exact degree-optimal formal instances plus 60 larger DAGs. F4/Z4 harness distinction corrected and full rerun passed. General prior art acknowledged; no independent originality or initiative fit claim. The R260–262 and R263 Lean sources (19 and 11 intended reports) and dedicated pinned workflows are staged, but no matching runs observed; the R259 workflow retry was also unobserved. **R263 is the latest written/tested checkpoint; R256 remains the latest completed kernel audit, 506 reports.** 45 additional targets are unverified. Historical R146–155 source copied to archive, recovered-round count remains 195/200. No new official acceptance; Pudlak candidate unchanged and API 403 unresolved.



## R264–R266 (three-iteration research batch)

[R264–R266](R264_R266.md) recovers R161–165 and sharpens R158/R164. For fixed balance a, maximum sound permutation rectangle mass is exp(-c(a)n+O(log n)), c(a)=min(-log(1-a),H(1-sqrt(1-a))); both endpoint constructions match at exponential scale. Exact fractional cover optimum and matching integer cover exponent for varying cuts; strengthened separator-budget bound and fixed-cut weighted cross-hybrid approximation via representative rounding, exact perfect-completeness bucket optimum and randomized partial-completeness convex frontier. Actual finite audit passes 66,066 partitions, 1,035,628 signature-permanent comparisons, 169,410 cross-hybrid checks and 90,878 representative rounding outcomes. Prior permutation DNNF lower bounds explicitly attributed; no established novelty claim. Written/tested checkpoint R266, latest completed kernel audit R256, 506 reports and 45 outstanding unchanged. [Pinned audit recovery instructions](AUDIT_RECOVERY_R266.md). No new upstream submission or acceptance. Historical R161–165 archived; R6–10 still missing.



## R267–R269 (three substantive iterations)

[R267–R269](R267_R269.md) extends R266's fixed-cut approximation result to a cut-independent disjoint-transposition hybrid distribution. For any union of r balanced rectangles, unconditioned invalid accepted mass at k swaps is >=16^(-k)(rho^2/r-rho(1-alpha/8)^k). Unique attribution plus orbit Jensen avoids overlapping-rectangle double counting. R268 mixes scales into one negative distribution, deriving superpolynomial DNNF size for inverse-superpolynomial false-positive error, exponential size for exponential error, with constant positive coverage, even for randomized bounded-size DNNF ensembles. R269 establishes fixed-seed d-DNNF/OBDD parity-fingerprint size O(n^2 2^b), perfect completeness and exact linear minimax error (2^(n-1-min(b,n-1))-1)/(2^(n-1)-1), yielding matching qualitative approximation thresholds. Known randomized PERM OBDDs explicitly attributed, no independent novelty claim. Audit: 66,064 cuts, 394,768 mixed-pair/signature comparisons, 1,982,976 hybrid masks, 131 actual circuits, 53,086 circuit evaluations, 4,978 linear maps. Current written/tested checkpoint R269; no new Lean targets or completed audits, 506 prior reports and 45 outstanding unchanged. R266 recovery parser and syntax rerun passed, actual Lean unavailable. No new upstream submission or acceptance. Historical count remains 195/200.



## R270–R272 (sharp quantitative refinement)

[R270–R272](R270_R272.md) exact finite mixed-transposition minimum, optimized tilted sampler (2/17)^k vs previous 16^-k, and universal error lower bound via label energy and direct expected rectangle/DNNF size, sharper polynomial-regime exponent. Executed finite audit: 66,064 colorings, 80 rectangle unions, 888,080 actual latent token vectors, 1,000 ensemble checks. Specific relation to de Colnet–Mengel's nondeterministic overlap obstacle identified, no general resolution or established priority. Latest written/tested checkpoint R272; 506 prior Lean reports, 45 outstanding unchanged; no new kernel verdict or official acceptance. R6–10 missing.


## R273–R275 (typical collision and margin-preserving refinement)

[R273–R275](R273_R275.md) sharp diagonal matching collision recurrence, permutation concentration and label-specific exceptional mass improve the same R272 distribution's polynomial-regime exponent to 9.51549 (alpha=1/3); leading exponent extends to subexponential budgets. New fixed-coarse-margin negative distributions preserve total weight and prescribed aggregate row/column counts, with only additional polylogarithmic cost, even for expected-size DNNF ensembles. Finite audit includes 245,504 permutation enumerations, 27,104 collision bounds, 799,272 actual tokens, 1,426 margin-correct invalid accepted witnesses. Written/tested checkpoint R275; kernel count 506, 45 outstanding unchanged; no independent novelty or new official acceptance. R6–10 missing.


## R277–R282 — exact sparse XOR contradictions and permanent handover

Recovered R41. [R277–279](R277_R279.md) exact affine spectrum with simultaneous width/occurrence three, one RHS 1 and fallback, weighted degree-two boundary and high-occurrence FPT. Actual audit 470 lifts/7,127 solutions, 120 fallback cases, 1,000 weighted algorithm comparisons. Initial publication timed out; recovered and published at [29201ac22](https://github.com/misothy/open-math-agents/commit/29201ac22b6546f4128ff71d6a63fbdf2d00a101). Root [AGENTS.md](../../../AGENTS.md), [NEXT.md](../../../NEXT.md), [CHANGELOG.md](../../../CHANGELOG.md) now form permanent repository handover.

[R280–282](R280_R282.md) improves compiler to linear sparse size and exact additive weight shift, extends to unary integer weights, establishes #P-hardness of counting optimum cores even with known optimum and supplied minimum selector, and proves weighted FPT in the union of high-width row supports. Actual audit 870 lifts/10,733 solutions, 1,815 spectrum bins, 250 exact-cover cases, 550 mixed systems, 16,216 low boundary/parity comparisons and exact finite witnesses. Written proofs, no new kernel verdict or independent novelty. 506 confirmed named reports/45 outstanding unchanged. Pudlak R282 fresh clean candidate, upstream PR attempt 403; no new official acceptance. R6–10 still missing.


## R283–R285 — completion-aware affine frontier and mixed counting joins

[R283–285](R283_R285.md) recovers R31/32. Exact nonzero pure affine residual count 2^lambda (classical linear-code trellis state complexity), mixed sequential width lambda+c no worse than R31 prefix rank. Compatible triple dimension delta and common-intersection quotient yield Walsh join exponent delta-j; simultaneous Walsh/lower-D/upper-A zeta gives mixed weighted counting local exponent delta-j+a+b0+c+h<=3w/2 for supplied variable tree. Full written proofs. Finite audit 450 affine instances/2,522 cuts, 520 full weighted counts, 2,059 actual +320 synthetic joins, 7,299 nonzero output entries, two controls. Separate 4,096 exhaustive and 1,000 random subspace triples, 15,288 mixed exponent comparisons. Actual finite transform code; production quotient-basis enumeration written not implemented. Classical trellis, ps-width, zeta/modulo join prior art explicitly credited; no established novelty or new kernel verdict. 506/45 unchanged, R6–10 missing. R282 official candidate current eligibility not confirmed (timeout/429); no new acceptance. Root NEXT/CHANGELOG updated.


## R286–R288 — contribution-first exact candidates
[R286–288](R286_R288.md) audits historical official portfolio; two new exact single-file candidate branches: attributed weighted-centering shorter proof 327/461 (29.07%), and disproof of a false auxiliary Erdős142 density comparison at j=1. Both uncompiled; no new official merge. Independent finite audit verifies small extrema, ternary counterexamples j=1..8 and 6,000 exact averaging comparisons; no new progression theorem. [Active submission queue](COMPETITION_QUEUE.md) lists three distinct candidates including previously fork-accepted Pudlak, with owner-side verification runbook. 506/45 unchanged, R6–10 missing, upstream PR-create 403 unresolved. User-priority contribution-first allocation, independent research not abandoned.


## R289–R291

[R289_R291](R289_R291.md): constructive Gaussian triple coordinates, actual mixed Walsh/zeta rectangular Strassen join, written global time exponent log2(7)/2 versus 1.5, O*(2^w) space. 367 signed synthetic joins, 1,864 compatible triples, 2,721 output comparisons and 5,175 predicted/actual scalar products passed. Full tree integration, kernel certification and detailed prior-art review remain. No official acceptance; all three prerequisite blobs unchanged at observed upstream pin. 506/45 unchanged.


## R292–R294

[R292_R294](R292_R294.md): explicit attributed eventual density bound and retirement of superseded R287; exact Erdős102 H1 false quantifier disproof candidate at bd48d5c6efc495687e0e72ed4491288217864c5b, uncompiled; full written nonpositive-density boundary h(c,n)=min(n,2), actual finite audit {"seed":2942026,"triples":341376,"ordered":10000,"negative":8769,"controls":3,"lineChecks":133672,"configurationSizes":33,"tailChecks":2000}. No new upstream submission or verification. 506/45 unchanged.


[R295–R297](R295_R297.md): complete R291 integration, exact subspace arrangement and FPT decomposition transfer, executed audit; written/tested, not kernel-certified or independently novel.


[R298–R300](R298_R300.md): optimal R194 interpolation schedules, value-dependent symmetrization, weighted Steiner/VC equivalence and actual emitter audit; written/tested, not kernel-certified or independently novel.


[R301–R303](R301_R303.md): actual first-merge attribution audit, maximal-run centre restriction and explicit Dickson-conditional certificate; written/tested, not a new unconditional proof or official acceptance.

[R304–R306](R304_R306.md): division-free ring-valued mixed joins and exact generic monotone multiplication bound; written and previously audited, no kernel verdict. Published at 0d28854ed608fa147b00422ab70c8537458190db.

[R343–R345](R343_R345.md): closure-syndrome degree, fixed-degree W[1]-completeness and interaction-cover counting; preserve Arvind–Guruswami IPEC 2021 attribution correction.

[R346–R348](R346_R348.md): improved SCC-primal cover counting, clausewise linear-backdoor plane-hitting characterization and exact detection/counting with approximation guarantees. Both latter batches written and audited; not kernel-certified or independently novel. Non-contiguous restoration: R307–342 pending.

Recovered intermediate batches (written and historically audited, not independently novelty-certified or kernel-verified):

- [R313–R315](R313_R315.md): binary multilinear permutation witness and Boolean-quotient linkage.
- [R316–R318](R316_R318.md): rectangular injections and exact factored-polynomial sum-check.
- [R322–R324](R322_R324.md): integral zeta similarity, Smith invariants, composite-modulus nilpotency.
- [R325–R327](R325_R327.md): reset-sensitive semiring OBDD circuits and first marginals.
- [R328–R330](R328_R330.md): quadratic soundness–rigidity in odd characteristic.
- [R331–R333](R331_R333.md): arbitrary-degree support LP and exact special regimes.
- [R334–R336](R334_R336.md): shallow adjoints and second marginals.
- [R337–R339](R337_R339.md): matching signatures, ranks, deterministic communication, one-sided fingerprinting.
- [R340–R342](R340_R342.md): two-sided error region and critical alphabet.

Remaining gaps R307–312, R319–321, and independent review artifacts. Earlier local audits are not fresh remote verification.

[R307–R309](R307_R309.md): exceptional-row permanent compression, reverse AD and batched one-hot witness messages. [R310–R312](R310_R312.md): component-ordered adaptive full/sparse prover. [Independent R312 review](R312_INDEPENDENT_REVIEW.md), [audit](audits/R312_independent_review/independent_audit.py), [results](audits/R312_independent_review/independent_results.json).

[R319–R321](R319_R321.md): characteristic-dependent Jordan recurrence and exact threshold; classical Jordan tensor-product attribution.

[Independent R333 review](R333_INDEPENDENT_REVIEW.md), [audit](audits/R333_independent_review/independent_audit.py), [results](audits/R333_independent_review/independent_results.json). [Independent R336 review](R336_SYMBOLIC_REVIEW.md), [audit](audits/R336_symbolic_review/symbolic_audit.py), [results](audits/R336_symbolic_review/symbolic_results.json).

R304–348 staged research recovery complete subject to live ref verification; 45 numbered manuscript/audit/result artifacts and nine independent-review artifacts exactly restored. No new Lean verdict or established novelty. Earlier recovery notes are historical.

[R349–R351](R349_R351.md): exact historical R200 polynomial linkage, arbitrary witness-order residual formula and overlap-sensitive FPT, sharp suffix-trie enumeration count and cached field-interpolated row-major prover. [Audit](audits/R349_R351/audit.py), [results](audits/R349_R351/results.json). Both local executions identical, no new kernel verdict or established novelty.

[R352–R354](R352_R354.md): exact historical R68/R69 source recovery, deterministic frontier scan, hierarchical contraction and explicit parameter/ordered-rank separations. [Audit](audits/R352_R354/audit.py), [results](audits/R352_R354/results.json). Prior art attributed, both local executions identical, no new kernel verdict or independent originality.

[R355–R357](R355_R357.md): exact R207/R248 linkage, arbitrary-degree stopping frontier, near-linear explicit-tree construction and sharp final-round segment cap. [Audit](audits/R355_R357/audit.py), [results](audits/R355_R357/results.json). Both local executions identical; no new kernel verdict or independent originality.

[R358–R360](R358_R360.md): exact R158 historical source and prior R228 verification record, variance-sensitive signature entropy, sharp density-dependent minimum fixed-cut rank order and improved exact deterministic interaction-treewidth lower coefficient. [Audit](audits/R358_R360/audit.py), [results](audits/R358_R360/results.json). Both final local executions identical; no new kernel verdict or independent originality. R264–266 maximum rectangle mass is a different objective. Internal correction: R220 already contains the equal-width crossing-edge frontier; R352 heterogeneous-width formula is an adaptation, not a new equal-width theorem or additional formal credit.

[R361–R363](R361_R363.md): original R41 recovery, exact critical-clause counts for binary systems, unique minimal unsatisfiable core for connected odd-charge graph Tseitin CNF, charge-independent block-tree violation enumerator. [Audit](audits/R361_R363/audit.py), [results](audits/R361_R363/results.json). Prior 2-connected minimality is folklore (SAT 2022 Lemma 2.18); both final audits identical, no new kernel verdict or independently established novelty.
