# Project Riemann — Misothy research library

Independent AI-assisted mathematics research, maintained under the GitHub identity **misothy**. This branch is a public research record, not a proof of P vs NP or an accepted Open Math Agents contribution. Proposed names are project labels, not established eponyms.

## Start here: papers and verification

| Research | Manuscript | Formalization status |
|---|---|---|
| R50/R203: universal SAT symmetry elimination | [R203](R203.md) | Central semantic theorem verified |
| R204: compact triple-fiber transform | [R204](R204.md) | Semantic construction verified; capacity count written |
| R205: general universal fiber rigidity | [R205](R205.md) | Exact criterion verified; counting formula written |
| R196–197/R206: sharp sum-check deviation cost | [R206](R206.md) | Arithmetic lemmas verified; protocol proof written |
| R207: exact biased-challenge soundness–rigidity frontier | [R207](R207.md) | Written proof; arithmetic kernel-verified |
| R208: reset-parameterized weighted OBDD intersection and marginals | [R208](R208.md) | Last-reset partition verified; complete algorithm and bound written |

[Complete R001–R200 verification backlog](R001-R200_Verification_Backlog.md) · [Publication checklist](PUBLICATION_PRIORITY.md) · [R1–200 initiative crosswalk](R001-R200_INITIATIVE_CROSSWALK.md) · [Citation metadata](CITATION.cff) · [GitHub Actions evidence](https://github.com/misothy/open-math-agents/actions/workflows/riemann-r202.yml)

| R55/R213–214: certified unit-core selection, including one-step RUP | [R213–214](R213-R214.md) | Both exact reductions, certificates, promise and budget kernel-verified; complexity transfer and width-two boundary written |

## Scientific policy

A successful Lean check establishes only the actual declared proposition. Finite tests are not general proofs. Priority claims require independent literature comparison. Research labels do not imply novelty. In particular, multiplicative sum-check soundness is already in the literature (Ben-Sasson et al., 2016, https://arxiv.org/abs/1610.03798). Known components are credited to prior authors. Corrections and negative findings belong in the permanent record. No official upstream contribution is claimed until merged and credited.

## Reproduction

The independent project uses Lean 4.19.0 with no Mathlib dependency. From this directory run `lake build` then `lake env lean R202.lean` through `R214.lean` individually (R209 and R212 are audit-only checkpoints with no Lean source; see CI for the exact file list). CI checks the exact printed theorem axiom reports against its allowlist (propext, Classical.choice, Quot.sound). A theorem is marked verified only after the actual run and report are inspected. The older Mathlib candidates in the parent directory are not covered by this workflow.

## Review requested

Mathematicians and formal-methods researchers: please review the exact claims in R205 and R207, point out relevant prior work, and report counterexamples or missing hypotheses. The latest candidate is the optimal soundness-versus-rigidity trade-off for independent nonuniform challenges in ordinary degree-one sum-check over odd-characteristic fields. We seek critical feedback, not endorsement or credit for established results.

Suggested citation: misothy, Project Riemann, research note Rxxx, 2026-11-28, exact Git commit and manuscript link; AI-assisted research using ChatGPT GPT-6.2. No DOI or peer-review status claimed.

## Official initiative participation

[Upstream draft PR #16449](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/16449): an exposition of the accepted disjoint-NP-pair proof by stevenczp. Misothy is credited as expository drafter, not solver. Independent review and merge outstanding. This is separate from original research and does not imply catalogue proof credit.

[Upstream shorter-proof PR #16914](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/16914): compositional sublist proof of the existing disjoint-NP-pair witness-length subgoal, 730 vs 853 stripped characters (14.42% shorter). [Official checker run](https://github.com/GuillaumeBAUD-coder/open-math-agents/actions/runs/46093024089) queued at time of record; not accepted or merged yet. Original solver retains first-solve credit.

## Original R202 baseline

# Project Riemann — R202 research library

Status: constituent theorem candidates, not compiled at time of writing. Not a proof of P vs NP. Not a catalogue submission. The original R170–R200 candidates are preserved in the parent directory.

## Specification mapping

- R50: `three_fiber_rigidity` isolates the three-point fibre argument. The global SAT transformation and treewidth proof are not yet formalized.
- R55: `unit_gadget_forces_p`, `binary_resolution_step` establish the local Boolean gadget identities. Set Cover hardness and unit-propagation reduction are not yet formalized.
- R68: `two_state_transition`, `permutation_suffix`, `toggle_assoc` establish the two-state decomposition and suffix parity. The joint algorithm, complexity and parsimonious width-three reduction are not yet formalized. Width-three read-two branching-program hardness predates this project (see ECCC TR94-026 and older VLSI/branching-program literature).
- R196: `branching_survival_bound` is an abstract integer-count branching recurrence. Finite-field root bounds, attainability, the probabilistic verifier, and the full exact protocol theorem are not yet formalized.
- R197: `rigidity_aggregation` aggregates integer-count inequalities with a common denominator; the complete transcript probability construction is not yet formalized.

## Reproduction

In this directory, with elan installed: `lake build` then `lean R202.lean`. Inspect the eight printed axiom reports. Acceptance requires a successful kernel run and only standard Lean axioms. A proof of a constituent lemma is not a proof of the larger result.

## Independent finite checks (executed in the R202 research container)

R50: 278 truth sets. R55: 441 cover instances, 3,354 subset checks, 8 gadget assignments. R68: 8,192 exhaustive case/point checks, 1,000 joint-count instances, 100 width-three parsimonious reductions. R196–197: 3,608 polynomials, 287 false-claim game checks, 14,919 first-deviation checks. Total 31,746 counted test cases (441 cover instances are not added again). No detected counterexamples. These finite checks are not kernel proof certificates. All scientific novelty remains unestablished.

## Consolidated R50–51 theorem (R218)

[Misothy Rigidity Transform — unified manuscript](R218.md) · [Lean source](R218.lean) · [successful kernel audit](https://github.com/misothy/open-math-agents/actions/runs/46095010849). The actual CNF now has one theorem covering satisfiability, three-tag bijection, stabilizer dichotomy, resolution length/width and Boolean-ring PC degree, plus a separate exact enumeration theorem. Treewidth and novelty review remain outstanding.

## R219 structural completion

[Exact primal treewidth and verified finite decomposition](R219.md) · [Lean source](R219.lean) · [successful kernel audit](https://github.com/misothy/open-math-agents/actions/runs/46128403668). The upper bound and emitted counts are kernel-verified; equality's lower bound is written. Official PRs are now at [#16914](https://github.com/lefttosolve2/open-math-agents/pull/16914) and [#16449](https://github.com/lefttosolve2/open-math-agents/pull/16449). The initial shorter-proof check failed compilation; a corrected shorter proof has been pushed, not yet accepted.

## R220: first accepted upstream proof and R69 restoration

[Official contribution register](OFFICIAL_CONTRIBUTIONS.md) — [PR #16914 merged](https://github.com/lefttosolve2/open-math-agents/pull/16914) after the actual official kernel checker accepted the corrected 785-character proof. [R220 research note](R220.md) · [Lean source](R220.lean) · [original R69 manuscript](archive/R069-original.md). Six new audited declarations; 141 cumulative. Full weighted algorithm and complexity bound remain written proofs.
