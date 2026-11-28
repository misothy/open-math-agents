# Release assessment — R253–R255

User-approved batch of three substantive iterations. R253 written main theorem + actual compiler audit + eight clean Lean reports; R254 written direct p-projection and complete review manuscript + actual bounded-width/occurrence CNF and exact coefficient audit + ten formal targets (corrected run); R255 written exact projection and optimal stopping theorem + actual exhaustive rank-prefix and exact rational audit + nine formal targets. R252 bridge closed. Three complete written results do not imply all interfaces mechanized.

Highest-value candidate: R254. Exact correspondence to GP Lemma 4.2 equation (5), and existence question in 7.8, characteristic !=2. VNP-completeness is unconditional, not proof of VP!=VNP. This is released in the research branch as a review manuscript, not externally submitted. Read [R254](R254.md) for proof, limits, and reproduction. Prior work/priority check is not independent peer review. Formalization of the generated CNF to the canonical coefficient and class-completeness transfer remains to be done. Actual initiative tree had no matching statement located; no upstream merge candidate from R254.

Official candidate: pre-existing Pudlak H2 remains eligible at inspected upstream; previous create-PR 403 unresolved, no duplicate attempt. Manual comparison https://github.com/lefttosolve2/open-math-agents/compare/main...misothy:riemann/pudlak-shorter-r241?expand=1 . One earlier accepted shorter contribution #16914, no new credit. Next R256 recommended: focused publication refinement, independent source comparison, actual CNF bijection and first-clause bridge in Lean, and exact target mapping; do not make a public novelty/official claim until gates met. No new missing R6–10 material recovered.

R254 corrected audit passed all ten reports, cumulative 471 including R252 bridge and R253; R255 retry pending, not counted. R254 is the priority review manuscript, not an accepted upstream theorem.

Second R255 run [46200425131/job 141151139235](https://github.com/misothy/open-math-agents/actions/runs/46200425131/job/141151139235): eight of nine clean reports, including affine_projection_iff, plan_le, full_attain and fixed_gap; only terminal_value failed. Third source 63637fc9af2caf018c4b74731759090c3c4413a9 explicitly supplies the inverse cancellation, [run 46200621136](https://github.com/misothy/open-math-agents/actions/runs/46200621136) submitted, in progress. No new full-run count until successful complete audit.

## R256 superseding assessment

R255 final audit all nine passed, 480 cumulative. R254 existence priority downgraded: Hrubes 2015 supplies VNP-complete multilinearizations, opposite units wrap them as GP canonical coefficients. [R256 research note](R256.md) strengthens the precise restriction to width two, occurrence three, |K|>2, with occurrence-two VP upper bound and F2 circuit-size hardness/barrier. Release to research branch for review only, no claim of first answer or upstream merger. Full restricted theorem review and formal scope remain explicit. Next regular batch should rotate to other historical/official research targets.


## Final R256 kernel verdict

[Corrected run 46202859453/job 141158783353](https://github.com/misothy/open-math-agents/actions/runs/46202859453/job/141158783353) completed success, source 588510619f3da14cab20a2a998e74b173f5c050c. All 26 named axiom reports directly inspected, only permitted propext, Classical.choice, Quot.sound. Includes actual list-CNF first-falsification/unit coefficient, exact paired projection and signed implication cycle equivalence. Cumulative 506 completed reports (480+26), not a count of independent theorems. Full specific signed DS compiler-to-enumerator bridge and occurrence-two graph/transfer theorem, VNP class transfer and F2 barrier remain written and audited, not end-to-end kernel-certified. No novelty or external acceptance claim.
