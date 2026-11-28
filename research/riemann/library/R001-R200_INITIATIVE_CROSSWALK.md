# R209 — Historical research to initiative crosswalk (first-pass triage)

2026-11-28. This is a conservative topic-level crosswalk of ALL 200 indexed rounds, not a completed theorem-by-theorem novelty review. R006–010 have missing source records. Preserve the earliest project derivation date and statement separately from later refinements; internal rediscovery is not external prior art.

## Evidence checked

Upstream recursive Git tree snapshot a027aa5295a851cb3cafe99690ff20e078ff354c: 3871 proof, 1740 reduction, 2492 statement Lean files. This is the repository file inventory, not the complete open-problem catalogue. Read curated catalogue source and selected reduction files. Live desk/catalogue access was unsuccessful in R208; availability/assignment not confirmed. No claim that every catalogue entry or Lean file was read. Exact matches require checking types, hypotheses, conclusion and current status.

## Strongest target-level leads

- Erdős 78: [range avoidance reduction](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/main/reductions/Erdos78.erdos_78.variants.strongly_explicit.R1.H1.R2.lean), H1 requires uniform polynomial-time avoidance for stretch A^3-A to A^3. R176–185 has counting/hitting-set results and conditional hardness; none yet constructs the required g. H2/H3 under the parent strongly_explicit.R1 have proof files (not necessarily the H2/H3 in R1.H1.R2). Do not confuse these IDs. Highest exact-target research lead.
- [Disjoint NP pairs](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/main/proofs/DisjointNPPairs.no_complete_disjoint_NP_pair.variants.exists_of_NP_eq_coNP.lean): known implication already has an upstream proof. R121–145, especially R126, relevant to the open nonexistence conjecture, not a proof of it. Our [expository PR #16449](https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/16449) is open draft; solver credit remains with original solver.
- [Pudlak optimal proof systems](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/main/reductions/PudlakFiniteDomain.sat_no_p_optimal_proof_system.variants.exists_of_P_eq_NP.R1.lean): H1 branching on decidable language, H2 polynomial retraction gives p-optimal proof system. Both subproofs and parent have proof files. R51/R55/R121–145 are different restrictions, not a contribution to these completed steps.
- [Integer factorization reduction](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/main/reductions/PolyTime.isPolyTime_primeFactorsList.R1.lean): H1 promised factorial-coprimality query; H2–H4 polytime guard, search, division. No proof file observed for these subgoals in snapshot. R184 modular noncancellation is not a factorial-coprimality algorithm. Keep as separate target, not a match.
- [Square-root sum reduction](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/main/reductions/PolyTime.isPolyTime_squareRootSumTwoSided.R1.lean): near-tie comparison H1 and polytime pairing H3; H2/H4 proof files present. No historical theorem shown to imply remaining hypotheses.
- [Curated catalogue](https://github.com/GuillaumeBAUD-coder/open-math-agents/blob/main/data/sources/curated.json) contains log-rank, evasiveness, OMv, Berman–Hartmanis, one-way functions, matrix-multiplication exponent. These are thematic leads, not exact solved obligations. Need exact formal statement and current desk status.

## Round-level screening

| Round | Original research focus | Publication workstream | Initiative comparison (first pass) |
|---|---|---|---|
| R001 | Coefficient flattening, Boolean arithmetization and rank barriers | P10 | Standalone exact counting; no exact catalogue match established |
| R002 | Low-degree spectral filters, locality and Hermite bottlenecks | P10 | Standalone exact counting; no exact catalogue match established |
| R003 | Trace-amplitude positivity, independence and indistinguishable jets | P10 | Standalone exact counting; no exact catalogue match established |
| R004 | Violation moments, collisions and contraction | P10 | Standalone exact counting; no exact catalogue match established |
| R005 | Exact three-state orbit compression and boundary model counting | P10 | Standalone exact counting; no exact catalogue match established |
| R006 | Original round record not recovered | RECOVER | Original source missing; cannot assess |
| R007 | Original round record not recovered | RECOVER | Original source missing; cannot assess |
| R008 | Original round record not recovered | RECOVER | Original source missing; cannot assess |
| R009 | Original round record not recovered | RECOVER | Original source missing; cannot assess |
| R010 | Original round record not recovered | RECOVER | Original source missing; cannot assess |
| R011 | Lean experimental suite: finite examples of algebraic and Boolean barriers | P10 | Archived tests/spectral SAT; entropy-influence only thematic |
| R012 | 30-approach screening and finite controls; Lean source archive | P10 | Archived tests/spectral SAT; entropy-influence only thematic |
| R013 | 40-approach screening and specification-gap audit | P10 | Archived tests/spectral SAT; entropy-influence only thematic |
| R014 | 100-approach finite experiment suite | P10 | Archived tests/spectral SAT; entropy-influence only thematic |
| R015 | 100 experiments on exact composition and related boundaries | P10 | Archived tests/spectral SAT; entropy-influence only thematic |
| R016 | 1,000 finite experiments and generated Lean candidates | P10 | Archived tests/spectral SAT; entropy-influence only thematic |
| R017 | 1,000 screened approaches, 40 deeper investigations, five proof drafts | P10 | Archived tests/spectral SAT; entropy-influence only thematic |
| R018 | Further 1,000 screening cases, 40 investigations and five drafts | P10 | Archived tests/spectral SAT; entropy-influence only thematic |
| R019 | Spectral analogy to RH; no established transfer to P vs NP | P10 | Archived tests/spectral SAT; entropy-influence only thematic |
| R020 | Positive spectral certificates and Fourier/XOR moments | P10 | Archived tests/spectral SAT; entropy-influence only thematic |
| R021 | CNF-to-XOR extraction and rational spectral certificates | P10 | Archived tests/spectral SAT; entropy-influence only thematic |
| R022 | Cycle inequalities and rational quadratic certificates | P06/P10 | Proof-system and rank methods; Pudlak and log-rank thematic, not matching |
| R023 | Signed graph SOS and local marginal counterexamples | P06/P10 | Proof-system and rank methods; Pudlak and log-rank thematic, not matching |
| R024 | Algebraic UNSAT certificates and bounded-degree dual witnesses | P06/P10 | Proof-system and rank methods; Pudlak and log-rank thematic, not matching |
| R025 | Cutting planes, pigeonhole principle, Hall and modular matching examples | P06/P10 | Proof-system and rank methods; Pudlak and log-rank thematic, not matching |
| R026 | DPLL-resolution invariants, certified recoding and portfolio methods | P06/P10 | Proof-system and rank methods; Pudlak and log-rank thematic, not matching |
| R027 | Binary pigeonhole and cubic Tseitin proof constructions | P06/P10 | Proof-system and rank methods; Pudlak and log-rank thematic, not matching |
| R028 | Affine knowledge compilation | P06/P10 | Proof-system and rank methods; Pudlak and log-rank thematic, not matching |
| R029 | Rank projection, exact fibers and forced-variable complexity | P06/P10 | Proof-system and rank methods; Pudlak and log-rank thematic, not matching |
| R030 | Nonlinear Fourier quotients | P06/P10 | Proof-system and rank methods; Pudlak and log-rank thematic, not matching |
| R031 | Frontier-rank compression | P06/P10 | Proof-system and rank methods; Pudlak and log-rank thematic, not matching |
| R032 | Minimal parity messages and Fourier dimension | P06/P10 | Proof-system and rank methods; Pudlak and log-rank thematic, not matching |
| R033 | Shared linear boundary invariants and low-rank barriers | P06/P10 | Proof-system and rank methods; Pudlak and log-rank thematic, not matching |
| R034 | Renamable Horn, backdoor branching and equality substitution | P06/P10 | Proof-system and rank methods; Pudlak and log-rank thematic, not matching |
| R035 | Certified portfolio: proof length versus computational cost | P06/P10 | Proof-system and rank methods; Pudlak and log-rank thematic, not matching |
| R036 | Scheduling and decomposition of certified algorithms | P06/P10 | Proof-system and rank methods; Pudlak and log-rank thematic, not matching |
| R037 | Lifting subcube contradiction cores | P06/P10 | Proof-system and rank methods; Pudlak and log-rank thematic, not matching |
| R038 | Proof-preserving elimination and existence masking | P06/P10 | Proof-system and rank methods; Pudlak and log-rank thematic, not matching |
| R039 | Bounded variable elimination and clause growth | P06/P10 | Proof-system and rank methods; Pudlak and log-rank thematic, not matching |
| R040 | Extended resolution, gate-selection counterexamples and DAG trimming | P06/P10 | Proof-system and rank methods; Pudlak and log-rank thematic, not matching |
| R041 | NP-completeness of minimum XOR contradiction core on UNSAT inputs | P06 | Certified proof optimization; Pudlak optimal proof systems (different model) |
| R042 | Bounded AND/XOR proof checking and exponential ANF growth | P06 | Certified proof optimization; Pudlak optimal proof systems (different model) |
| R043 | Local Boolean proof DAGs | P06 | Certified proof optimization; Pudlak optimal proof systems (different model) |
| R044 | Conjunction normalization and ROBDDs | P06 | Certified proof optimization; Pudlak optimal proof systems (different model) |
| R045 | ROABP identity testing and hidden weighted bit | P02/P05 | OBDD and communication rank; wpc-log-rank-conjecture, restricted models only |
| R046 | Communication rank and all-order width lower bounds for easy 2-CNF | P02/P05 | OBDD and communication rank; wpc-log-rank-conjecture, restricted models only |
| R047 | Isolation parity and group-algebra cancellation | P03 | Rigidification and counting; wpc-berman-hartmanis-conjecture, no isomorphism established |
| R048 | Symmetry divisibility of solution counts | P03 | Rigidification and counting; wpc-berman-hartmanis-conjecture, no isomorphism established |
| R049 | Symmetry quotient and complexity of recognizing symmetry | P03 | Rigidification and counting; wpc-berman-hartmanis-conjecture, no isomorphism established |
| R050 | Rigidifying SAT via three-point fibers, preserving count up to factor three | P03 | Rigidification and counting; wpc-berman-hartmanis-conjecture, no isomorphism established |
| R051 | Retractions preserving resolution length/width and polynomial-calculus degree | P06/P09 | Pudlak optimal proof system/retraction route already has proof files; different hypotheses |
| R052 | Extended-resolution constructions and proof-checking pipeline | P06/P09 | Pudlak optimal proof system/retraction route already has proof files; different hypotheses |
| R053 | Parity and algebraic proof construction | P06/P09 | Pudlak optimal proof system/retraction route already has proof files; different hypotheses |
| R054 | Certified proof-system transformations | P06/P09 | Pudlak optimal proof system/retraction route already has proof files; different hypotheses |
| R055 | NP-completeness of selecting an optimal subset of certified unit lemmas | P06/P09 | Pudlak optimal proof system/retraction route already has proof files; different hypotheses |
| R056 | Covering constraints and graph/treewidth tractability distinctions | P06/P09 | Pudlak optimal proof system/retraction route already has proof files; different hypotheses |
| R057 | High treewidth versus short proofs; structural upper bounds | P06/P09 | Pudlak optimal proof system/retraction route already has proof files; different hypotheses |
| R058 | Bounded-occurrence algebraic normalization and balanced decomposition | P05/P09 | Algebraic normalization; no exact catalogue match established |
| R059 | Single-polarity acceleration and weighted-path obstruction | P05/P09 | Algebraic normalization; no exact catalogue match established |
| R060 | Support extraction and repeated-variable barriers | P05/P09 | Algebraic normalization; no exact catalogue match established |
| R061 | Row-repair and algebraic normalization | P05/P09 | Algebraic normalization; no exact catalogue match established |
| R062 | Higher support layers and combinatorial extraction | P05/P09 | Algebraic normalization; no exact catalogue match established |
| R063 | Dense jets and circuit representations | P05/P09 | Algebraic normalization; no exact catalogue match established |
| R064 | Tensor-power obstruction, Booleanity certificates and IPS | P05/P09 | Algebraic normalization; no exact catalogue match established |
| R065 | Solver reflection and proof transfer | P05/P09 | Algebraic normalization; no exact catalogue match established |
| R066 | Consistency frontiers and accepting polynomials | P05/P09 | Algebraic normalization; no exact catalogue match established |
| R067 | Fixed-order linear representation and rank discovery | P05/P09 | Algebraic normalization; no exact catalogue match established |
| R068 | Sharp width-two/width-three OBDD intersection boundary | P02 | OBDD joint weighted counting; no exact catalogue match established |
| R069 | Positive existential-query obstruction | P02 | OBDD joint weighted counting; no exact catalogue match established |
| R070 | Quantified reconstruction and source-aware learning of promised circuits | P05 | Algebraic reconstruction; no exact match established |
| R071 | Recurrence tests and conditional algebraic hardness | P05 | Algebraic reconstruction; no exact match established |
| R072 | Adequacy and refinement of algebraic representations | P05 | Algebraic reconstruction; no exact match established |
| R073 | Geometric separation and exponential degree | P05 | Algebraic reconstruction; no exact match established |
| R074 | Evaluation duality and conditional construction | P05 | Algebraic reconstruction; no exact match established |
| R075 | Regular implicit lifting under explicit premises | P05 | Algebraic reconstruction; no exact match established |
| R076 | Full-rank implicit reconstruction | P05 | Algebraic reconstruction; no exact match established |
| R077 | Directional Hasse deflation | P05 | Algebraic reconstruction; no exact match established |
| R078 | Residue-width root extraction | P05 | Algebraic reconstruction; no exact match established |
| R079 | Boolean-domain rigidity and easy counterexamples | P05 | Algebraic reconstruction; no exact match established |
| R080 | Universal line-test suites | P05 | Algebraic reconstruction; no exact match established |
| R081 | Succinct local certificates and EXPTIME | P07/P09 | Strategy and isolation; disjoint NP pairs/Pudlak thematic |
| R082 | Strategy compression | P07/P09 | Strategy and isolation; disjoint NP pairs/Pudlak thematic |
| R083 | Dependency summation | P07/P09 | Strategy and isolation; disjoint NP pairs/Pudlak thematic |
| R084 | Modular strategy equivalence | P07/P09 | Strategy and isolation; disjoint NP pairs/Pudlak thematic |
| R085 | Nilpotent degree filter | P07/P09 | Strategy and isolation; disjoint NP pairs/Pudlak thematic |
| R086 | Scalar polynomial functions over truncated rings | P07/P09 | Strategy and isolation; disjoint NP pairs/Pudlak thematic |
| R087 | Probe interpolation and uniqueness | P07/P09 | Strategy and isolation; disjoint NP pairs/Pudlak thematic |
| R088 | Scalar representability and NP-hardness questions | P07/P09 | Strategy and isolation; disjoint NP pairs/Pudlak thematic |
| R089 | Local degree tests and Boolean range | P07/P09 | Strategy and isolation; disjoint NP pairs/Pudlak thematic |
| R090 | Compilation of compatible scalar functions | P07/P09 | Strategy and isolation; disjoint NP pairs/Pudlak thematic |
| R091 | Adaptive sparse compilation | P07/P09 | Strategy and isolation; disjoint NP pairs/Pudlak thematic |
| R092 | Conditional circuit compilation under P=NP | P07/P09 | Strategy and isolation; disjoint NP pairs/Pudlak thematic |
| R093 | Field versus jet evaluation | P07/P09 | Strategy and isolation; disjoint NP pairs/Pudlak thematic |
| R094 | Universal bounded-weight isolation | P07/P09 | Strategy and isolation; disjoint NP pairs/Pudlak thematic |
| R095 | Exact support zero-testing | P07/P09 | Strategy and isolation; disjoint NP pairs/Pudlak thematic |
| R096 | Gap-MCSP targets and hardness magnification | P07 | Meta-complexity and query bounds; wpc-evasiveness-conjecture only thematic (different query model) |
| R097 | Subcube composition | P07 | Meta-complexity and query bounds; wpc-evasiveness-conjecture only thematic (different query model) |
| R098 | Query and input-dependency barriers | P07 | Meta-complexity and query bounds; wpc-evasiveness-conjecture only thematic (different query model) |
| R099 | Robust partial truth tables | P07 | Meta-complexity and query bounds; wpc-evasiveness-conjecture only thematic (different query model) |
| R100 | Coefficient recognition and formal hardness distinctions | P07 | Meta-complexity and query bounds; wpc-evasiveness-conjecture only thematic (different query model) |
| R101 | Equality embedding | P07 | Meta-complexity and query bounds; wpc-evasiveness-conjecture only thematic (different query model) |
| R102 | Random masks and selectors | P07 | Meta-complexity and query bounds; wpc-evasiveness-conjecture only thematic (different query model) |
| R103 | Streaming and cut bounds | P07 | Meta-complexity and query bounds; wpc-evasiveness-conjecture only thematic (different query model) |
| R104 | Adaptive parity sketches | P07 | Meta-complexity and query bounds; wpc-evasiveness-conjecture only thematic (different query model) |
| R105 | Sparse localization by polynomial remainders | P07 | Meta-complexity and query bounds; wpc-evasiveness-conjecture only thematic (different query model) |
| R106 | Parity completeness of supplied-circuit remainder | P07 | Meta-complexity and query bounds; wpc-evasiveness-conjecture only thematic (different query model) |
| R107 | Template decoder complexity | P07 | Meta-complexity and query bounds; wpc-evasiveness-conjecture only thematic (different query model) |
| R108 | Signed disjunction sketches | P07 | Meta-complexity and query bounds; wpc-evasiveness-conjecture only thematic (different query model) |
| R109 | Direct coordinate-window lower bounds | P07 | Meta-complexity and query bounds; wpc-evasiveness-conjecture only thematic (different query model) |
| R110 | Adaptive signed-disagreement queries | P07 | Meta-complexity and query bounds; wpc-evasiveness-conjecture only thematic (different query model) |
| R111 | Fixed-budget round/query tradeoffs | P07 | Meta-complexity and query bounds; wpc-evasiveness-conjecture only thematic (different query model) |
| R112 | One-round randomized isolation | P07 | Meta-complexity and query bounds; wpc-evasiveness-conjecture only thematic (different query model) |
| R113 | Universal isolation of succinct discrepancy | P07 | Meta-complexity and query bounds; wpc-evasiveness-conjecture only thematic (different query model) |
| R114 | Two-batch membership by samples and disjunct tests | P07 | Meta-complexity and query bounds; wpc-evasiveness-conjecture only thematic (different query model) |
| R115 | Randomized three-batch membership | P07 | Meta-complexity and query bounds; wpc-evasiveness-conjecture only thematic (different query model) |
| R116 | Batched linear evaluation | P04 | Linear XOR complexity; wpc-omv-conjecture only thematic (different computational model) |
| R117 | Explicit cancellation-free XOR lower bound | P04 | Linear XOR complexity; wpc-omv-conjecture only thematic (different computational model) |
| R118 | Fast unrestricted XOR computation via Fourier methods | P04 | Linear XOR complexity; wpc-omv-conjecture only thematic (different computational model) |
| R119 | Efficient completion of partial labels | P04 | Linear XOR complexity; wpc-omv-conjecture only thematic (different computational model) |
| R120 | Conditional hard partial-label construction | P04 | Linear XOR complexity; wpc-omv-conjecture only thematic (different computational model) |
| R121 | Monotone interpolation for resolution | P09 | DisjointNPPairs / PudlakFiniteDomain: precise overlap in topics; known conditional implications already have proof files |
| R122 | Matching/Hall interpolation | P09 | DisjointNPPairs / PudlakFiniteDomain: precise overlap in topics; known conditional implications already have proof files |
| R123 | Logarithmic-negation inverter | P09 | DisjointNPPairs / PudlakFiniteDomain: precise overlap in topics; known conditional implications already have proof files |
| R124 | Mixed-polarity interpolation | P09 | DisjointNPPairs / PudlakFiniteDomain: precise overlap in topics; known conditional implications already have proof files |
| R125 | Dual-rail interpolation | P09 | DisjointNPPairs / PudlakFiniteDomain: precise overlap in topics; known conditional implications already have proof files |
| R126 | Canonical disjoint NP pairs | P09 | DisjointNPPairs / PudlakFiniteDomain: precise overlap in topics; known conditional implications already have proof files |
| R127 | Single-valued search | P09 | DisjointNPPairs / PudlakFiniteDomain: precise overlap in topics; known conditional implications already have proof files |
| R128 | Uniformity and PIT | P09 | DisjointNPPairs / PudlakFiniteDomain: precise overlap in topics; known conditional implications already have proof files |
| R129 | Lexicographic minimality certificates | P09 | DisjointNPPairs / PudlakFiniteDomain: precise overlap in topics; known conditional implications already have proof files |
| R130 | Certified isolation | P09 | DisjointNPPairs / PudlakFiniteDomain: precise overlap in topics; known conditional implications already have proof files |
| R131 | Local uniqueness | P09 | DisjointNPPairs / PudlakFiniteDomain: precise overlap in topics; known conditional implications already have proof files |
| R132 | Prefix uniqueness | P09 | DisjointNPPairs / PudlakFiniteDomain: precise overlap in topics; known conditional implications already have proof files |
| R133 | Bounded-exception isolation | P09 | DisjointNPPairs / PudlakFiniteDomain: precise overlap in topics; known conditional implications already have proof files |
| R134 | Ordered dense affine restrictions | P09 | DisjointNPPairs / PudlakFiniteDomain: precise overlap in topics; known conditional implications already have proof files |
| R135 | Rare successful dense-hash certificates | P09 | DisjointNPPairs / PudlakFiniteDomain: precise overlap in topics; known conditional implications already have proof files |
| R136 | Affine substitution, limitations and degree preservation | P09 | DisjointNPPairs / PudlakFiniteDomain: precise overlap in topics; known conditional implications already have proof files |
| R137 | Polynomial-calculus affine projection / XOR trees | P09 | DisjointNPPairs / PudlakFiniteDomain: precise overlap in topics; known conditional implications already have proof files |
| R138 | Padding and degree-to-monomial-size transfer | P09 | DisjointNPPairs / PudlakFiniteDomain: precise overlap in topics; known conditional implications already have proof files |
| R139 | Proof-size/probability tradeoffs and bounded-degree extensions | P09 | DisjointNPPairs / PudlakFiniteDomain: precise overlap in topics; known conditional implications already have proof files |
| R140 | Conditional semantic depth-three / simultaneous hardness (archive variants) | P09 | DisjointNPPairs / PudlakFiniteDomain: precise overlap in topics; known conditional implications already have proof files |
| R141 | Circuit Booleanity certificates | P09 | DisjointNPPairs / PudlakFiniteDomain: precise overlap in topics; known conditional implications already have proof files |
| R142 | IPS definitional-extension elimination | P09 | DisjointNPPairs / PudlakFiniteDomain: precise overlap in topics; known conditional implications already have proof files |
| R143 | Conditional affine IPS robustness | P09 | DisjointNPPairs / PudlakFiniteDomain: precise overlap in topics; known conditional implications already have proof files |
| R144 | Canonical IPS certificates in VNP | P09 | DisjointNPPairs / PudlakFiniteDomain: precise overlap in topics; known conditional implications already have proof files |
| R145 | Conditional hardness of a canonical proof for an easy contradiction | P09 | DisjointNPPairs / PudlakFiniteDomain: precise overlap in topics; known conditional implications already have proof files |
| R146 | Finite-field functional versus Boolean circuit complexity | P05 | Functional algebraic complexity; wpc-omega-equals-two only thematic |
| R147 | Easy finite-field reciprocal | P05 | Functional algebraic complexity; wpc-omega-equals-two only thematic |
| R148 | Common-zero indicator certificates | P05 | Functional algebraic complexity; wpc-omega-equals-two only thematic |
| R149 | Conditional transfer with exceptional high-degree terms | P05 | Functional algebraic complexity; wpc-omega-equals-two only thematic |
| R150 | Denominator primes in rational IPS | P05 | Functional algebraic complexity; wpc-omega-equals-two only thematic |
| R151 | Degree-independent one-variable normalization | P05 | Functional algebraic complexity; wpc-omega-equals-two only thematic |
| R152 | Formula boundaries | P05 | Functional algebraic complexity; wpc-omega-equals-two only thematic |
| R153 | Gate-interaction treewidth | P05 | Functional algebraic complexity; wpc-omega-equals-two only thematic |
| R154 | Equivalence certificates | P05 | Functional algebraic complexity; wpc-omega-equals-two only thematic |
| R155 | Conditional structural lower bounds for easy predicates | P05 | Functional algebraic complexity; wpc-omega-equals-two only thematic |
| R156 | Bounded-width synthesis | P05 | Functional algebraic complexity; wpc-omega-equals-two only thematic |
| R157 | Separator rank | P05 | wpc-log-rank-conjecture: rank/communication distinction, no general upper bound |
| R158 | Communication rank | P05 | wpc-log-rank-conjecture: rank/communication distinction, no general upper bound |
| R159 | Linear interaction width for permutation predicates | P05 | wpc-log-rank-conjecture: rank/communication distinction, no general upper bound |
| R160 | Exact recombination and low-width fingerprints | P05 | wpc-log-rank-conjecture: rank/communication distinction, no general upper bound |
| R161 | Approximate rank | P05 | wpc-log-rank-conjecture: rank/communication distinction, no general upper bound |
| R162 | Probabilistic rank | P05 | wpc-log-rank-conjecture: rank/communication distinction, no general upper bound |
| R163 | Black-box fingerprint gate complexity | P05 | wpc-log-rank-conjecture: rank/communication distinction, no general upper bound |
| R164 | Varying decompositions and one-sided lower bounds | P05 | wpc-log-rank-conjecture: rank/communication distinction, no general upper bound |
| R165 | Multiplication defeating general decomposition bounds | P05 | wpc-log-rank-conjecture: rank/communication distinction, no general upper bound |
| R166 | Normalized products and VP=VNP | P05/P08 | Symbolic compilation and oracle barriers; P vs NP conditional or restricted models |
| R167 | Numerical evaluation and modular counting | P05/P08 | Symbolic compilation and oracle barriers; P vs NP conditional or restricted models |
| R168 | Uniformization assuming P=NP | P05/P08 | Symbolic compilation and oracle barriers; P vs NP conditional or restricted models |
| R169 | Symbolic compiler equivalence under P=NP | P05/P08 | Symbolic compilation and oracle barriers; P vs NP conditional or restricted models |
| R170 | Exact existential-query lower bound | P05/P08 | Symbolic compilation and oracle barriers; P vs NP conditional or restricted models |
| R171 | Audit of F2 foundation (not independently established) | P08 | Witness compression, hardness assumptions; wpc-berman-hartmanis-conjecture / wpc-one-way-functions thematic |
| R172 | Conditional local witness compression and hierarchy | P08 | Witness compression, hardness assumptions; wpc-berman-hartmanis-conjecture / wpc-one-way-functions thematic |
| R173 | Conditional average-case E hardness | P08 | Witness compression, hardness assumptions; wpc-berman-hartmanis-conjecture / wpc-one-way-functions thematic |
| R174 | Robust succinct unique-CNF witnesses under P=NP | P08 | Witness compression, hardness assumptions; wpc-berman-hartmanis-conjecture / wpc-one-way-functions thematic |
| R175 | Assignment-preserving encoding obstruction | P08 | Witness compression, hardness assumptions; wpc-berman-hartmanis-conjecture / wpc-one-way-functions thematic |
| R176 | Universal hitting-set cardinality bounds | P08 | Erdos78 strongly_explicit R1.H1.R2.H1: exact range-avoidance target located; R180 different direction, no implication yet |
| R177 | Seed compression | P08 | Erdos78 strongly_explicit R1.H1.R2.H1: exact range-avoidance target located; R180 different direction, no implication yet |
| R178 | Randomized hitting-set constructions and bounds | P08 | Erdos78 strongly_explicit R1.H1.R2.H1: exact range-avoidance target located; R180 different direction, no implication yet |
| R179 | Uniformity and hitting-set generation | P08 | Erdos78 strongly_explicit R1.H1.R2.H1: exact range-avoidance target located; R180 different direction, no implication yet |
| R180 | Succinct hitting sets imply NP circuit hardness under stated parameters | P08 | Erdos78 strongly_explicit R1.H1.R2.H1: exact range-avoidance target located; R180 different direction, no implication yet |
| R181 | Nisan–Wigderson parameters and formal hardness | P08 | Erdos78 strongly_explicit R1.H1.R2.H1: exact range-avoidance target located; R180 different direction, no implication yet |
| R182 | Formal versus functional complexity in generators | P08 | Erdos78 strongly_explicit R1.H1.R2.H1: exact range-avoidance target located; R180 different direction, no implication yet |
| R183 | Modular graph CNF / modular range inversion (archive variants) | P08 | Erdos78 strongly_explicit R1.H1.R2.H1: exact range-avoidance target located; R180 different direction, no implication yet |
| R184 | Fourier uncertainty and block-weight noncancellation (archive variants) | P08 | Erdos78 strongly_explicit R1.H1.R2.H1: exact range-avoidance target located; R180 different direction, no implication yet |
| R185 | Conditional modular generator graph obstruction (archive variants) | P08 | Erdos78 strongly_explicit R1.H1.R2.H1: exact range-avoidance target located; R180 different direction, no implication yet |
| R186 | Hardness-magnification threshold analysis | P07 | Gap-MCSP promise and degree; no exact catalogue match established |
| R187 | Tight Hamming separation for Gap-MCSP promise | P07 | Gap-MCSP promise and degree; no exact catalogue match established |
| R188 | Deterministic and randomized query complexity | P07 | Gap-MCSP promise and degree; no exact catalogue match established |
| R189 | Sketches versus hashing | P07 | Gap-MCSP promise and degree; no exact catalogue match established |
| R190 | Near-maximal polynomial degree and easy threshold negative control | P07 | Gap-MCSP promise and degree; no exact catalogue match established |
| R191 | Formal-to-Boolean transfer bottleneck | P05 | Function-algebra embedding / DAG compiler; no exact catalogue match established |
| R192 | One-hot tensors and representations | P05 | Function-algebra embedding / DAG compiler; no exact catalogue match established |
| R193 | Faithful finite function-algebra matrix embedding bound | P05 | Function-algebra embedding / DAG compiler; no exact catalogue match established |
| R194 | Reuse-sensitive shared-DAG normalization compiler | P05 | Function-algebra embedding / DAG compiler; no exact catalogue match established |
| R195 | Black-box normalization and evaluation barriers | P05 | Function-algebra embedding / DAG compiler; no exact catalogue match established |
| R196 | Exact optimal sum-check soundness | P01 | Sum-check / honest prover complexity; no exact catalogue match established |
| R197 | Robust interactive prover rigidity | P01 | Sum-check / honest prover complexity; no exact catalogue match established |
| R198 | Honest sum-check provers and modular counting | P01 | Sum-check / honest prover complexity; no exact catalogue match established |
| R199 | Conditional efficient interactive strategies and PSPACE | P01 | Sum-check / honest prover complexity; no exact catalogue match established |
| R200 | Easy one-hot prover versus conditional formal permanent hardness | P01 | Sum-check / honest prover complexity; no exact catalogue match established |

## Required next steps per theorem

1. Recover original theorem and proof verbatim, version/hash, earliest derivation record.
2. Check validity and assumptions, including conditional F1/F2 and representation restrictions.
3. Compare exact claim against external literature and official catalogue obligations independently.
4. Formalize the complete original theorem in Lean; verify actual proposition, axiom allowlist, and reproducibility.
5. Where exact catalogue fit exists, follow its lease and one-file PR protocol. Otherwise prepare independent manuscript with attribution and relevant citations. No unrelated promotional PRs.
6. Obtain independent review; publish and record acceptance separately. Later extensions are optional, not prerequisites for original publication.
