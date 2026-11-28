import Mathlib

/-!
Project Riemann: preliminary formalization candidates from rounds 170 and 193.
These are standalone lemmas, not submissions to a catalogue target.
They have not yet been compiled against the repository's pinned Lean toolchain.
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

end RiemannResearch
