import Mathlib

open scoped BigOperators

/-!
Project Riemann: preliminary formalization candidates from rounds 170 and 193.
These are standalone lemmas, not submissions to a catalogue target.
Checkpoint 201 extends the original lemmas with reconstructed consequences.
None of these declarations has yet been compiled against the pinned toolchain.
-/

namespace RiemannResearch

/-- An existence query on a full universe cannot distinguish a single
deleted point unless the query is precisely that singleton. -/
theorem deletion_indistinguishable
    {α : Type*} [DecidableEq α] (Q : Finset α) (a : α)
    (h : Q ≠ {a}) :
    Q.Nonempty ↔ (Q.erase a).Nonempty := by
  constructor
  · intro hn
    by_contra he
    have hsub : Q ⊆ {a} := by
      intro x hx
      by_cases hxa : x = a
      · simp [hxa]
      · exact False.elim (he ⟨x, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩)
    obtain ⟨x, hx⟩ := hn
    have hxa : x = a := Finset.mem_singleton.mp (hsub hx)
    apply h
    apply Finset.Subset.antisymm hsub
    intro y hy
    have hya : y = a := Finset.mem_singleton.mp hy
    simpa [hya, hxa] using hx
  · rintro ⟨x, hx⟩
    exact ⟨x, (Finset.mem_erase.mp hx).2⟩

/-- Pointwise nonzero vectors with mutually annihilating linear projections
are independent in the precise finite-sum sense. This is the core of the
faithful matrix-algebra dimension obstruction. -/
theorem orthogonal_projection_coefficients
    {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype I] [DecidableEq I]
    (v : I → V) (E : I → V →ₗ[K] V)
    (hn : ∀ i, v i ≠ 0)
    (hd : ∀ i, E i (v i) = v i)
    (ho : ∀ i j, i ≠ j → E i (v j) = 0)
    (c : I → K) (hs : ∑ i, c i • v i = 0) :
    ∀ i, c i = 0 := by
  intro i
  have he : (∑ j, c j • E i (v j)) = 0 := by
    simpa only [map_sum, map_smul, map_zero] using congrArg (E i) hs
  have hsum : (∑ j, c j • E i (v j)) = c i • v i := by
    calc
      (∑ j, c j • E i (v j)) = c i • E i (v i) := by
        apply Finset.sum_eq_single i
        · intro j _ hj
          rw [ho i j (Ne.symm hj), smul_zero]
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      _ = c i • v i := by rw [hd i]
  rw [hsum] at he
  exact (smul_eq_zero.mp he).resolve_right (hn i)


/-- R170 reconstruction: distinguishing the full universe from each
single-point deletion requires a separate singleton query for each point.
The query family may be the full-universe execution path of a deterministic
adaptive algorithm. This theorem itself only formalizes that path. -/
theorem deletion_query_card_lower_bound
    {α I : Type*} [Fintype α] [Fintype I] [DecidableEq α]
    (Q : I → Finset α)
    (h : ∀ a : α, ∃ i : I,
      ¬ ((Q i).Nonempty ↔ ((Q i).erase a).Nonempty)) :
    Fintype.card α ≤ Fintype.card I := by
  classical
  have hs : ∀ a : α, ∃ i : I, Q i = {a} := by
    intro a
    obtain ⟨i, hi⟩ := h a
    refine ⟨i, ?_⟩
    by_contra hn
    exact hi (deletion_indistinguishable (Q i) a hn)
  choose idx hidx using hs
  have hinj : Function.Injective idx := by
    intro a b hab
    have he : ({a} : Finset α) = {b} := by
      calc
        ({a} : Finset α) = Q (idx a) := (hidx a).symm
        _ = Q (idx b) := congrArg Q hab
        _ = {b} := hidx b
    simpa using he
  exact Fintype.card_le_of_injective idx hinj

/-- All singleton queries suffice, so the cardinality bound is tight. -/
theorem singleton_queries_distinguish
    {α : Type*} [DecidableEq α] :
    ∀ a : α, ∃ i : α,
      ¬ ((({i} : Finset α)).Nonempty ↔
        (({i} : Finset α).erase a).Nonempty) := by
  intro a
  refine ⟨a, ?_⟩
  simp

/-- R193 reconstruction: mutually annihilating projections require at least
as many dimensions as there are nonzero projected vectors. -/
theorem orthogonal_projection_dimension_bound
    {K V I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] [Fintype I] [DecidableEq I]
    (v : I → V) (E : I → V →ₗ[K] V)
    (hn : ∀ i, v i ≠ 0)
    (hd : ∀ i, E i (v i) = v i)
    (ho : ∀ i j, i ≠ j → E i (v j) = 0) :
    Fintype.card I ≤ Module.finrank K V := by
  have hli : LinearIndependent K v :=
    Fintype.linearIndependent_iff.mpr
      (orthogonal_projection_coefficients v E hn hd ho)
  exact hli.fintype_card_le_finrank

/-- Specialization to n by n matrix-unit labels. The hypotheses do not
automatically follow from an arbitrary nonlinear representation. -/
theorem matrix_unit_projection_dimension_bound
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (n : ℕ)
    (v : Fin n × Fin n → V) (E : Fin n × Fin n → V →ₗ[K] V)
    (hn : ∀ i, v i ≠ 0)
    (hd : ∀ i, E i (v i) = v i)
    (ho : ∀ i j, i ≠ j → E i (v j) = 0) :
    n * n ≤ Module.finrank K V := by
  simpa using orthogonal_projection_dimension_bound v E hn hd ho

end RiemannResearch

#print axioms RiemannResearch.deletion_indistinguishable
#print axioms RiemannResearch.orthogonal_projection_coefficients
#print axioms RiemannResearch.deletion_query_card_lower_bound
#print axioms RiemannResearch.singleton_queries_distinguish
#print axioms RiemannResearch.orthogonal_projection_dimension_bound
#print axioms RiemannResearch.matrix_unit_projection_dimension_bound
