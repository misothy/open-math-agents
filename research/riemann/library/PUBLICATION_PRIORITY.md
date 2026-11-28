# Project Riemann — Publication priority checklist (R210)

Each item must pass statement audit, independent mathematical proof, literature comparison, reproducibility, kernel verification of the full main theorem where feasible, and external review before claiming established novelty. Known results remain useful as formalizations, not original discoveries. Publishing a dated research note is not peer review.

| Priority | Candidate | Historical rounds | Present status | Next acceptance gate |
|---|---|---|---|---|
| P01 | Exact soundness–rigidity frontier for biased degree-one sum-check | R196–200, R206–207 | Written frontier proof and finite audit; arithmetic formalization underway | Full finite-field/transcript proof; independent prior-work review |
| P02 | Original width-two intersection and mixed-width weighted counting (R68–69); R208 extension separate | R45–46, R68–69, R208 | Last-reset partition kernel-verified; original full algorithm/complexity proof outstanding | Formalize original R68–69 statements and check exact literature first; extension optional |
| P03 | Compact universal SAT rigidification and orbit capacity | R50, R203–205 | Central criterion and compact construction verified; capacity formula written | Formalize orbit enumeration; verify novelty of application |
| P04 | Explicit linear-circuit separations and label completion | R117–119 | Historical derivations | Recheck upper/lower bounds and known cancellation-free constructions |
| P05 | Faithful algebra embedding and shared-DAG normalization | R193–194 | Partial candidate | Restore exact statements and verify dimension versus representation claims |
| P06 | Optimal certified lemma selection and XOR cores | R41–55 | Local identities verified | Compare restricted optimization problems with established proof hardness |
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
| I01 | Erdős 78 `strongly_explicit.R1.H1.R2.H2` | Written constructive proof with exact cubic seed budget; finite codec audit | Full pinned Lean proof including `IsPolyTime`; desk brief and assignment |
| I01b | Erdős 78 `strongly_explicit.R1.H1.R2.H1` | R176–185 audited: no unconditional avoidance algorithm | Uniform polynomial-time avoidance; do not assume P=NP |
| I02 | Complete disjoint NP pairs | R126 classical canonical-pair result; R129–130 certified-isolation bottleneck | Audit R131–145 for exact novel reductions; conditional NP=coNP proof already upstream |
| I03 | Optimal propositional proof systems | R51 restriction preservation and R55 restricted lemma-selection hardness are distinct from p-optimality | Formalize original R51/R55; check exact conjecture before claiming relevance |
| I04 | Log-rank | R158 signature-block structure implies logarithmic communication for permutation predicate family | Complete rank and protocol cost formalization; not general log-rank |

See [R210 audit and exact H2 construction](R210.md). P02 original R68–69 remains outstanding; prioritize the four initiative targets without replacing the original independent publication record.
