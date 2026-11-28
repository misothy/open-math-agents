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
