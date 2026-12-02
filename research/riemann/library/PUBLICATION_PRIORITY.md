# Project Riemann — Publication priority checklist (R242)

Each item must pass statement audit, independent mathematical proof, literature comparison, reproducibility, kernel verification of the full main theorem where feasible, and external review before claiming established novelty. Known results remain useful as formalizations, not original discoveries. Publishing a dated research note is not peer review.

| Priority | Candidate | Historical rounds | Present status | Next acceptance gate |
|---|---|---|---|---|
| P01 | Exact soundness–rigidity frontier for biased degree-one sum-check | R196–200, R206–207 | Written frontier proof and finite audit; arithmetic formalization underway | Full finite-field/transcript proof; independent prior-work review |
| P02 | Original R68–69 mixed-width counting, monotone segment compilation and tuple oracle bound; R208 extension separate | R45–46, R68–69, R208 | Last-reset, reversal, interleaving and deterministic boundary semantics kernel-verified; weighted algorithms written and tested | Formalize weighted recurrence and finite gate bound; exact external novelty comparison |
| P03 | Original SAT rigidification plus exact proof-complexity preservation; compact transform and orbit capacity separate | R50–51, R203–205 | Unified CNF semantics, exact enumeration, joint proof budgets, finite decomposition and emitted counts verified | Exact treewidth lower bound written; independent novelty review and publication preparation |
| P04 | Explicit linear-circuit separations and label completion | R117–119 | Historical derivations | Recheck upper/lower bounds and known cancellation-free constructions |
| P05 | Faithful algebra embedding and shared-DAG normalization | R193–194 | Partial candidate | Restore exact statements and verify dimension versus representation claims |
| P06 | Certified unit-core selection, including one-step RUP; XOR cores separate | R41–55, R213–214 | Original and strengthened exact reductions, certificates, UNSAT promise, budget and width-two boundary kernel-verified | Formalize complexity transfer; independent novelty review |
| P07 | Gap-MCSP and meta-complexity | R187–190 | Historical derivations | Audit promise and representation assumptions |
| P08 | Succinct hitting sets and modular counting | R176–185 | Conditional claims | Audit padding and quantifiers; no unconditional hardness claim |
| P09 | Algebraic proof complexity and IPS | R121–145 | Historical derivations | Check transfer assumptions and known literature |
| P10 | Exact symmetry-aware counting and archived experimental work | R1–40 | Recovered records incomplete | Recover R6–10 and rerun reproducible experiments |

## Historical-first policy

Our R1–200 results are the primary publication assets, not external prior art. Complete and audit the original claims before proposing new extensions. Record historical derivation dates and source variants. The [R001–R200 initiative crosswalk](R001-R200_INITIATIVE_CROSSWALK.md) assigns each round to a publication workstream and records provisional catalogue overlap. A topic match is not a proof match. Keep independent literature novelty and initiative eligibility as separate gates.

## Publication stages

- [x] Recover historical index (195/200 rounds located).
- [x] Complete first-pass 200-round initiative crosswalk against available repository and curated catalogue evidence.
- [ ] Complete exact statement-level mapping against full live catalogue, reconcile original source variants and missing records.
- [x] Establish public proof library and external kernel workflow.
- [x] Add public manuscript index and citation metadata.
- [x] Correct prior-work attribution for multiplicative sum-check soundness (2016).
- [ ] Fully formalize a publication's main theorem, not just constituent lemmas.
- [ ] Obtain independent literature/technical review.
- [x] Open a legitimate upstream expository draft for independent review ([#16449](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/16449)); not yet accepted and not an original proof submission.
- [ ] Submit a suitable exact catalogue contribution or a research manuscript to an appropriate venue.
- [ ] Record real upstream acceptance or peer-review outcome.

Do not confuse repository visibility with readership, citations or scientific acceptance.

## Initiative priority queue (R210)

| ID | Exact target / research area | Current evidence | Next gate |
|---|---|---|---|
| I01 | Erdős 78 `strongly_explicit.R1.H1.R2.H2` | Written construction; generic coverage and numeric saving verified in R211; deterministic tower tested | Instantiate interpolation, bit packing and full pinned Lean proof including `IsPolyTime`; desk brief and assignment |
| I01b | Erdős 78 `strongly_explicit.R1.H1.R2.H1` | R176–185 audited: no unconditional avoidance algorithm | Uniform polynomial-time avoidance; do not assume P=NP |
| I02 | Complete disjoint NP pairs | R126 classical canonical-pair result; R129 fallback semantic equivalence verified; R130 certified-isolation bottleneck | Audit R131–145 for exact novel reductions; conditional NP=coNP proof already upstream |
| I03 | Optimal propositional proof systems | R51 restriction preservation and R55 restricted lemma-selection hardness are distinct from p-optimality | Formalize original R51/R55; check exact conjecture before claiming relevance |
| I04 | Log-rank | R158 signature-block structure implies logarithmic communication for permutation predicate family | Complete rank and protocol cost formalization; not general log-rank |

See [R210 audit and exact H2 construction](R210.md). P02 original R68–69 remains outstanding; prioritize the four initiative targets without replacing the original independent publication record.

## R211 historical audit correction

See [R211](R211.md) for restored historical candidates, explicit external prior-art distinctions, and the verified H2 coverage interface. A low historical P-vs-NP checkpoint score is not a novelty verdict. Separate original result, algorithmic novelty, and formalization utility. R119's bare existential circuit-size upper bound has stronger external prior art; its constructive and depth claims are separately reviewable. R50–51, R55, R69, R158, R184 and R194 are retained as exact-statement candidates, not claimed novel. Do not remove any original theorem solely because it was derived in an earlier project round.

## R213–214 publication and official competition

[Original R55 and new RUP-core theorem](R213-R214.md): both reductions are kernel-verified; 94 cumulative audited declarations, with no forbidden axioms. The full complexity-class transfer and width-two proof are written, not yet kernel-formalized. The historical R55 text is preserved in archive/R055-original.md. [Upstream shortest-proof PR #16914](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/16914) is submitted under the official shorter-proof rule; one modified file, 14.42% reduction, [checker run](https://github.com/GuillaumeBAUD-coder/open-math-agents/actions/runs/46093024089) pending. This is separate from original novelty. H2 Ramsey and H3 already have upstream submissions; H2 passed the official checker pending human review; no duplicate submitted. Log-rank statement also pending upstream. Continue exact target checks, no promotional or unrelated PRs.

## R215–216 update

[R215](R215.lean) completes the width-two RUP boundary in the original UP model. [R216](R216.md) verifies the general joint resolution inference-count/width budget equivalence and concrete R50 specialization, with the original R51 archived. 108 cumulative audited declarations; no forbidden axioms. Full Polynomial Calculus degree, exact semantic linkage and independent novelty review are outstanding. PR #16914 official checker still queued at last check; no merge credit.

## R217 update

[R217](R217.md) completes the Boolean-ring PC degree theorem and the [direct CNF bridge](R217Bridge.lean) for the original R50 clauses. 118 cumulative audited declarations; no forbidden axioms. The finite count, semantic Point linkage, treewidth and external novelty review remain outstanding. Official PR #16914 checker was still queued at the last check.

## R218 update

[R218](R218.md) consolidates the original R50–51 theorem. [Lean source](R218.lean) connects actual CNF semantics, exact three-tag enumeration, stabilizer dichotomy and both proof-budget regions. All ten new reports and 118 prior reports passed; 128 cumulative audited declarations. Treewidth, finite encoding size and external novelty review remain outstanding. SAT promise permits empty solution sets; no claim of semantically rigid UNSAT instances.

## R219 update

[R219](R219.md): original R50 treewidth upper bound and exact emitted list lengths kernel-verified; matching lower bound proved in writing. 135 cumulative audited declarations. Both official PRs remain open; the competitive proof's original checker rejected compilation, and a corrected 785-character candidate (vs 853) has been pushed to the same PR. Upstream is now `lefttosolve2/open-math-agents`. Next historical candidate: R68–69, preserving original results rather than replacing them.

## R220 milestone: first official accepted mathematical contribution

[PR #16914](https://github.com/lefttosolve2/open-math-agents/pull/16914) merged 2026-11-28 09:06:01 UTC. The corrected 785-character proof replaced the 853-character incumbent after passing the initiative's actual kernel and axiom checker. See [official contribution register](OFFICIAL_CONTRIBUTIONS.md). This is a known-result proof improvement, not a confirmed original theorem. The expository draft remains open. Continue the historical publication queue independently.

## R220 research update

[R220](R220.md) restores the original R69 manuscript and verifies segment reversal, interleaving equivalence and boundary uniqueness. The crossing-edge frontier refinement uses O(m*d^(c+1)) semiring operations, c<=2k-1, and is written rather than fully formalized. Both implementations pass 1,320 weighted comparisons in total. 141 audited declarations. First official shorter proof merged; do not conflate upstream acceptance with independent originality review.

## R221 update

[R221](R221.md) verifies finite natural-weight path sums and exact reversal of deterministic histories; 147 cumulative audited declarations. The original R69 oracle barrier is sharpened in writing to the exact two-cardinality promise-game success frontier, implying qt>=N/2 at 2/3 success for single deletion. Full OBDD compilation/runtime and novelty comparison remain outstanding. PR #16914 is our confirmed first merged contribution; no additional upstream merge.

## R222 update

[R222](R222.md) formalizes the adaptive priority oracle, exposure bound and finite minimax arithmetic. The exact single-deletion finite-randomness optimum is floor(N*C/(2*N-L))/C, achieved by balanced cyclic sampling (written proof). Two executed audits total 394,318 checks. The expanded direct policy-to-lower-bound kernel audit is recorded separately in R222.md. Full multi-deletion combinatorics, cyclic attainment formalization, OBDD complexity proof and external novelty review remain outstanding. PR #16914 remains merged; no further official acceptance.

## R223 update

[R223](R223.md) establishes the written exact multiset packing characterization of the finite-randomness h-deletion promise game and an infinite family with optimum 1/2 for fixed fair randomness but unrestricted optimum tending to one. The adaptive-policy-to-sample-family necessity direction is kernel-verified in R223.lean; 164 cumulative audited declarations. Exhaustive audit of 193,046 sample multisets finds eight strict gaps to the rounded averaged bound. Converse and combinatorial consequences are written, external novelty unconfirmed. Keep R69 OBDD compilation and official catalogue contributions separate; no further upstream acceptance.

## R224 update

[R224](R224.md) completes the concrete packing-to-policy converse in the original oracle model. Together with R223, both list-sample equivalence directions are kernel-verified; 170 audited declarations. Quantitative randomness lower bound, exact disjoint-sampling regime and classical Johnson–Schönheim transfer are written results; audit covers 501,024 sample multisets and 3,000 schedule checks. Fixed-size set padding and independent originality review remain outstanding. No new upstream acceptance. Return to original R68–69 weighted compilation next.

## R225 update

[R225](R225.md) returns to original R69 mixed-width compilation. The explicit compiler into 2*m+1 unary-mask parity terms, singleton active output, and per-assignment weight preservation are kernel-verified; 176 cumulative audited declarations. The O(m^2*d) product-state arithmetic algorithm is proved in writing and independently tested against exhaustive enumeration. Full semiring circuit linkage and original R68 hardness reduction remain outstanding, as does external novelty review. No additional upstream acceptance.

## R226 update

[R226](R226.md) recovers and kernel-verifies the semantic core of original R68's width-three parsimonious encoding, with actual clause and occurrence-consistency automata. 182 cumulative audited declarations. The occurrence-copy hardness technique has strong documented prior art (Ordyniak et al., KR 2024); no novelty claim for that mechanism. The finite read-once order certification, complexity transfer, and full R69 weighted product-state circuit linkage remain outstanding. PR #16914 remains merged; #16449 remains open. No new upstream submission.

## R227 update

[R227](R227.md) links the original R225 compiler to the aligned product-state recurrence and exact joint natural-weight count, with both alignment and assignment enumeration explicitly hypothesized. All ten new reports and 182 prior reports passed; 192 cumulative audited declarations. The O(m^2*d) gate bound, construction of valid alignments from arbitrary read-once orders, semiring generalization, and finite circuit implementation are written arguments, not fully kernel-certified. R68 prior-art overlap is documented; no independent novelty conclusion. No new upstream acceptance. Next priority: recover original R158 communication-rank theorem and complete its exact rank and protocol formalization.

## R228 update

[R228](R228.md) recovers original R158 from the archived [R156–160 manuscript](archive/R156-R160-original.md) and verifies the actual permutation block decomposition, representative row basis, finite coefficient independence and signature protocol. 199 cumulative audited declarations. Exact rank over every field, the one-way bit count and balanced-partition exponential rank bounds are written consequences; standard matrix-rank library and probability formalization remain outstanding. Prior PERMUT_n work by Briquel, Koiran and Meer is explicitly acknowledged. No new upstream submission or acceptance. Next: formalize original R157 separator factorization and connect R159's interaction-treewidth lower bound to R158.

## R229 update

[R229](R229.md) verifies original R157 separator indicator-sum factorization under unique witnesses, direct permutation-signature injection without uniqueness, and actual local-scope factorization from no cross edges. All eight new audited declarations passed; 207 cumulative. The R159 treewidth theorem and finite cardinality conversion remain written mathematics; strong prior art from Mengel and Wallon (2019) rules out novelty claims for the foundational treewidth bound. No further upstream acceptance. Next priority: recover original R184 modular noncancellation construction and its exact block-weight theorem, retaining outstanding R157–159 proof obligations.

## R230 update

[R230](R230.md) recovers original R184 and verifies the local emitted block clauses, actual independent auxiliary enumeration, exact integer weighted extension count, and complete recursive tensor-grid nonzero induction. All twelve new audited declarations passed; 219 cumulative. Exhaustive audit evaluates 4,789,611 tensor points and 300 actual extended CNF instances. Classical tensor-code product distance and weighted-to-unweighted counting are prior art; the specific compact modular-graph application requires external review. F2's external exact_count_and_sat target statement is recovered, not independently proof-audited; R185 remains conditional. No new upstream submission or acceptance. Next: formalize original R185 nonuniform covering-list argument and check the exact F2 proof scope, then resume R194.

## R231 update

[R231](R231.md) verifies the finite exact covering-list argument with five audited declarations (224 cumulative), reconstructs original R185's conditional modular-graph obstruction, and records the exact universal tensor-list dimension barrier. The actual external F2 proof source is recovered at a pinned commit, not independently rebuilt or axiom-audited. The finite-to-asymptotic transfer and external originality review remain outstanding. Executed audit covers 5,050 small hit matrices and 73,750 exact miss counts. No further upstream acceptance. Next priority: original R194 shared-DAG normalization.

## R232 update

[R232](R232.md) recovers R194 and refines the shared-DAG compiler by trimming irrelevant context assignments. Six local semantic/interpolation reports passed (230 cumulative). The written live-overlap parameter and exact domain-set resource formulas give a sharper bound with no extra 2^h factor. Independent audit passes 3956 assignments and 520 resource formula pairs; the explicit nested family has exponential versus linear compiler states. Full global circuit formalization and international novelty review outstanding. No new upstream acceptance. Next: global compiler and path-domain count formalization, then R196–197.

## R233 update

[R233](R233.md) verifies the global recursive normalization evaluation on an expression model under explicit finite-key enumeration hypotheses and the live-domain propagation step. Five new audited declarations passed (235 cumulative). An actual shared arithmetic DAG emitter (not sparse expansion) passes 40,095 assignment comparisons, 2,450 syntactically disjoint products and 310 exact emitted-vertex counts. The exact circuit-size formula and global DAG support invariant are written proofs and executable audits, not kernel-certified size theorems. No new upstream acceptance; novelty remains unconfirmed. Next priority: original R196–197 exact sum-check and prover rigidity, with outstanding R194 finite-key/DAG proof obligations tracked.

## R234 update

[R234](R234.md) recovers original R196–200 and verifies finite adaptive-tree false rejection, first-deviation rigidity, perfect rigidity, and extremal-tree validity and exact counts. Nine new audited reports passed (244 cumulative). The written characteristic-sensitive refinement is sharp: the first true-claim deviation at a linear round in characteristic two has zero repair challenges, rather than one. The field-specific proof and actual protocol linkage are written and independently tested (61,298 nonzero polynomials, 1,174 schedules, 5,000 trees), not kernel-certified field theorems. The classical product soundness bound and prior formal sum-check work are acknowledged; no independent novelty conclusion or new upstream acceptance. Next: recover R198 honest-prover complexity and R200 numerical-versus-symbolic obstruction, then original R201–207 verifier/strategy results.

## R235 strategic realignment

[R235](R235.md): four verified literal-suffix collapse declarations (248 cumulative audit reports), 300 permanent evaluations, 3,800 residual sums and 129,000 suffix terms checked. R234's characteristic-sensitive refinement is earlier R206 work; chronology corrected. No new upstream merge; exact H2 now contested by PR #29084. See [execution policy](RESEARCH_EXECUTION_POLICY.md). Restore simultaneous official-target, main-theorem completion and portfolio-review workstreams. R6–10 remain missing. Next prioritize R207 actual biased-protocol linkage and a fresh exact eligible upstream target, while retaining R198/R200 formal polynomial/complexity obligations.

## R236 update

[R236](R236.md) stress-tests R207 against challenge-history adaptive distributions, derives the same exact frontier and uniqueness on reachable histories in writing, and kernel-verifies the two global weighted-tree inequalities under explicit Bellman hypotheses (four new reports, 252 cumulative). 109375 exhaustive schedules, 500 random trees, 394 actual affine-strategy comparisons and 220 attaining schedules passed. Prior work on unambiguous soundness acknowledged. The concrete field/protocol linkage and equality proof remain written; novelty unconfirmed. Current official rules recovered from upstream source; exact H2/H3 candidates contested; no new verified shorter proof or upstream submission. Mandatory checkpoint strategy stress test added to policy. Next close R207/R236 protocol linkage and prepare concise combined manuscript, while maintaining official queue and original historical obligations.

## R237 update

[R237](R237.md) is a consolidated review-ready written R207/R236 theorem package. Closes the local weighted affine-message optimization under explicit field consequences, four new audited reports (256 cumulative), first attempt passed. 184110 false-message evaluations, 10722 exact minima and 10722 true-deviation checks in five fields passed, plus duplicate-label negative control. Full protocol/field-instance/uniqueness mechanization still outstanding. Exact official Erdős142 H2 replacement candidate is 681 vs 850 counted characters; no matching open PR found; fork-only pinned checker preflight initiated, not yet accepted. Next verify actual preflight outcome, recheck incumbent and exact open PRs, submit only if eligible; complete full protocol linkage and solicit real external review when available.

## R238 update

[R238](R238.md) verifies exact recursive schedule uniqueness for the rational adaptive-tree certificate, six new reports (262 cumulative). Independent equality stress test checks 661 equality cases and 8422 reached nodes. Actual protocol linkage and novelty review remain outstanding. Official Erdős142 shorter proof passed pinned checker in fork, 681/850 chars; one-file submission branch prepared, PR creation rejected 403. No new upstream acceptance. Next prioritize another historical main theorem package, exact official status and independent review rather than redundant uniform sum-check extensions.

## R239 update

[R239](R239.md) consolidates the R68–69 boundary and proves a dynamic transition-matrix sweep improvement to O(m d^3 log(m+1)), with m+1 grouped cases and exact P-1+2m log2(P) eager product count. Seven audited grouped-partition/cache declarations passed (269 cumulative). 900 weighted comparisons, 4662 individual case counts, 19243 enumerated assignments passed. Standard dynamic monoid products and width-three hardness prior art acknowledged; specific mixed-order bound originality unconfirmed. Full matrix-semiring path-product, leaf indexing and arbitrary-order alignment/complexity linkage remain outstanding. Official candidate remains submission-ready but 403-blocked; two fresh inspected targets contested, no new upstream acceptance. Next: close actual matrix-product-to-partition linkage and finite indexing, then consolidate R50–51 rigidity with explicit scope.

## R240 update

[R240](R240.md) verifies actual natural-weight matrix multiplication, its action and associative product, padded cache recurrence, grouped joint sum under explicit alignment/enumeration/leaf hypotheses, and exact balanced leaf replacement and cost. Twelve new reports passed (281 cumulative). Independent audit: 1400 algebra checks, 4892 vector comparisons, 4542 actual updates. No new mathematical complexity claim; full constructive alignment and circuit emission remain outstanding. New optimal proof-system shorter candidate 376 vs 402 characters, official length and lint passed, pinned kernel verdict pending. Erdős142 prepared proof remains blocked by upstream PR permission. Next prioritize R50–51 consolidated rigidity transformation while tracking outstanding R68–69 linkage and competition verdicts.

## R241 update

[R241](R241.md) closes compact selector CNF semantics plus resolution and Boolean-ring PC budget preservation (7 new audited declarations; 288 cumulative). Written treewidth sandwich and exact minimax approximate XOR rigidity in fixed common-tag projected class, with retraction-preserving CNF compiler. Independent checks in audits/R241, including 67643 overlap checks and 768 PC feasibility comparisons. Full minimax/graph/compiler mechanization and external priority confirmation outstanding. Pudlak 376/402 candidate passed official pinned preflight; one-file branch prepared, submission permission unresolved. Prioritize finishing these proofs, recovering R6–10 and exact live initiative targets.

## R242

Exact common-tag coding equivalence; sharp projective q+1, k=1 all lengths, and multiples of q^k regimes; compact retractable CNF compiler. All independent audits passed; initial six-declaration Mathlib run failed on two elaboration errors; corrected, expanded ten-declaration audit pending verdict. Classical code techniques clearly identified, no confirmed priority. Official candidate remains prepared, no new acceptance. Finish verification then resume R207/R69 original packages and R6–10 recovery.

Second R242 Mathlib run: nine individual standard-axiom reports, one dependent rewrite failure. Third corrected run 46165000541 queued; no successful full audit yet.

## R243

R242 all ten reports passed, cumulative 298 full-workflow reports. R207/R236–238 actual affine game and real-valued probability linkage targeted; exact Bellman and attaining-plan declarations had clean individual reports in first failed audit, expanded 21-declaration candidate pending. New written slack conservation, sharp local stability and transcript TV bounds, executed exact audits. Existing formal sum-check literature explicitly acknowledged. No new official acceptance or independent novelty confirmation.

R243 third audit 46165825278: corrected three elaborations and added actual feasible-rigidity and slack-conservation certificates; 25 intended reports, no successful full audit yet.

## R244

R243 all 25 declarations passed; cumulative 323 full-workflow reports. New signed affine expansion for independently ordered width-two programs and dynamic Gray sweep with d-dimensional ring matrices, exact operation count and 784 executed comparisons. Formal alignment/enumeration audit pending. Earlier R69/R239 nonnegative algorithm retained for semirings. Classical algebra and dynamic products acknowledged; no independently confirmed priority or official acceptance.

R244 first audit eight clean individual reports, three elaboration errors corrected; expanded sixteen-declaration actual ring-DP audit 46166878059 pending. Additional executed Gray enumeration audit 48 parameter combinations, 72,092 tuples.

## R245

R244 sixteen passed, 339 cumulative full-workflow reports. R200 actual formal permanent and weighted one-hot collapse candidate, two-sparse all-prefix theorem and bounded-treewidth corollary (written; primary evaluator tested), R198 bounded-error conditional strengthening (written; fair-bit sampling tested). Original F1 remains unverified; no unconditional hardness or official acceptance. R245 audit pending.

R245 expanded arbitrary-prefix decomposition and row-homogeneous formal recovery. First checker failed on two syntax issues; 8 clean individual reports, 17-target corrected run pending. Further 400 arbitrary-prefix/28,800 term/1,440 coefficient checks passed.

## R246

R245 17 passed, 356 cumulative. Factored live-context normalization improves R194/R232/R233 actual gate overhead, exact domain closure count, no-regression and factor-four bound. Executed gate-level comparison with 50,481 checks, 826 exact context-set checks, 287 strictly smaller circuits of 413. Formal finite reachability and interpolation/tree-cost audit pending. No new official acceptance or independent novelty confirmation.

R246 targeted all-subset sharing family: exponential separation between the two eager emitters in overlap parameter, not minimum circuit size or input-size hardness. Seven further exact cases passed. First audit 12 clean individual reports, state_count corrected, expanded 16-target audit pending.

## R247

R246 16 passed, 372 cumulative. R243 actual real schedule, local and recursive global TV formal targets; new sharper depth-resolved transcript bound and maximum-rigidity endpoint classification with sharp coefficient written, exact rational audit 1764 checks incl 36 sharp witnesses. No independent novelty confirmation or new official acceptance. R247 audit pending.

R247 second audit: 11 of 15 clean individual reports incl actual real schedule and transcript hybrid. Third audit 19 targets includes closed coefficient and sharp endpoint upper bound; pending. Sharpness witness and multilinear encoding remain written.

## R248

Actual ordinary coefficient-message versus affine error-plan two-way translation and direct Boolean suffix sums (16 intended reports); separate stopping Lagrangian (6 intended reports). Exact full randomized frontier, fractional antichain LP and breakpoint theorem written. Direct enumeration and exact audits passed 720 strategy comparisons/roundtrips, 89,100 local transition checks, 1,356 whole deterministic frontier maps and 25,821 dual checks. Both kernel verdicts pending; R247 repair pending. No new official acceptance or independent novelty confirmation.

## R249

R247 and both R248 workflows fully passed (41 new reports, 413 cumulative). Consolidated adaptive affine sum-check manuscript with verified Bellman, stability, actual polynomial bridge and stopping support objective; exact coverage and endpoint degeneracy written with 11 formal targets pending. External review candidate, not journal submission or confirmed novelty. 1,568 exact tree tests/16 explicit pairs. No new official acceptance.

## R351
Exact historical R200 polynomial recovered from archive blob 3b10dd16843bd23af27ef44346a5d936a805f1a5; R318 is the original polynomial, not a replacement. R349–351 written arbitrary-order overlap-sensitive algorithm and cached row-major prover, two deterministic audits passed. Written linkage closed; full formal algorithm, degree/complexity and independent novelty review outstanding. No new named kernel report. R286 retired due exact shorter competitor. Rotate away from further routine permanent extensions.

## R354
Exact R68/R69 originals recovered, general-width geometric theorem refined with frontier and supplied-hierarchy algorithms, explicit order-rank separation. Two audits passed identically. R325–336 mixed-width circuit and marginals remain separate; full historical kernel linkage outstanding. Markov–Shi and Nisan theory credited. Rotate away from routine OBDD extensions. No new official acceptance or independent novelty confirmation.

## R357
Exact R207/R248 sources recovered. General-degree antichain frontier and near-linear root-curve algorithm, sharp final-round segment bound. Both local audits pass. Historical affine kernel reports already counted; arbitrary-degree and heap proof linkage remain written, no new kernel verdict. Rotate away from routine sum-check extensions.

## R360
Exact R158 recovered from archive/R156-R160-original.md and historical R228/R229 records. R358–360 sharp fixed-density minimum rank scale exp(n h(a))/sqrt(n), variance-sensitive entropy estimate, stronger exact deterministic interaction-treewidth coefficient. Two identical final audits; no new kernel verdict/novelty. R220 equal-width frontier predates R352; do not claim new equal-width theorem or double count. Next prioritize actual pinned Lean checks and complete eligible official proofs; recover R6–10 and R09/R10 exact sources. No unrestricted log-rank claim.

## R363
Exact R41 original recovered. R361–363 establish binary critical-clause counts, unique graph Tseitin MUS and exact weighted violation enumerator. Graph hypothesis checked by explicit nongraph counterexample. R41.D 2-connected case is folklore per SAT 2022 Lemma 2.18. Two final audits identical; no new kernel verdict/novelty. R6–10 exact originals still unavailable. Next actual authorized formal execution and complete eligible official proofs; rotate to different original theorem package.
