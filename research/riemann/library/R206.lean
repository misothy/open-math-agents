import Std

/-! R206: exact finite-count optimization for first-deviation rigidity.
Each round has q equiprobable outcomes, b false-claim survival outcomes,
and c incorrect-message survival outcomes at a true claim.
The finite-field root-count instantiation is proved in the research note,
not assumed to be kernel verified by this abstract file. -/
namespace RiemannR206

def badProduct : List (Nat × Nat) → Nat
  | [] => 1
  | r :: rs => r.1 * badProduct rs

def firstCosts (q : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | r :: rs => r.2 * badProduct rs :: (firstCosts q rs).map (fun x => q * x)

theorem misothy_costs_ge_false_survival (q : Nat) (rs : List (Nat × Nat))
    (h : ∀ r ∈ rs, r.1 ≤ r.2 ∧ r.2 ≤ q) :
    ∀ v ∈ firstCosts q rs, badProduct rs ≤ v := by
  induction rs with
  | nil => simp [firstCosts]
  | cons r rs ih =>
    have hr := h r (by simp)
    have ht : ∀ s ∈ rs, s.1 ≤ s.2 ∧ s.2 ≤ q := by
      intro s hs
      exact h s (by simp [hs])
    intro v hv
    simp only [firstCosts, List.mem_cons, List.mem_map] at hv
    rcases hv with hv | ⟨w,hw,he⟩
    · rw [hv]
      exact Nat.mul_le_mul_right _ hr.1
    · rw [← he]
      exact Nat.mul_le_mul (Nat.le_trans hr.1 hr.2) (ih ht w hw)

/-- Earliest permissible first deviation minimizes the rejection count,
on the common denominator q^(number of rounds), for all schedules. -/
theorem misothy_first_cost_minimal (q : Nat) (r : Nat × Nat)
    (rs : List (Nat × Nat))
    (h : ∀ s ∈ r :: rs, s.1 ≤ s.2 ∧ s.2 ≤ q) :
    ∀ v ∈ firstCosts q (r :: rs), r.2 * badProduct rs ≤ v := by
  have hr := h r (by simp)
  have ht : ∀ s ∈ rs, s.1 ≤ s.2 ∧ s.2 ≤ q := by
    intro s hs
    exact h s (by simp [hs])
  intro v hv
  simp only [firstCosts, List.mem_cons, List.mem_map] at hv
  rcases hv with hv | ⟨w,hw,he⟩
  · rw [hv]
    exact Nat.le_refl _
  · rw [← he]
    exact Nat.mul_le_mul hr.2 (misothy_costs_ge_false_survival q rs ht w hw)

theorem misothy_first_cost_attained (q : Nat) (r : Nat × Nat)
    (rs : List (Nat × Nat)) :
    r.2 * badProduct rs ∈ firstCosts q (r :: rs) := by
  simp [firstCosts]

-- In characteristic two an affine difference with zero endpoint sum
-- has zero linear coefficient. This statement abstracts addition and
-- the characteristic-two cancellation identity, rather than a field.
theorem char_two_affine_slope_zero {A : Type} (add : A → A → A)
    (zero a b : A) (hcancel : ∀ u v, add u (add u v) = v)
    (h : add a (add a b) = zero) : b = zero := by
  rw [hcancel] at h
  exact h

end RiemannR206

#print axioms RiemannR206.misothy_costs_ge_false_survival
#print axioms RiemannR206.misothy_first_cost_minimal
#print axioms RiemannR206.misothy_first_cost_attained
#print axioms RiemannR206.char_two_affine_slope_zero
