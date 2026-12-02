import Std

/-! R207: exact integer-scaled arithmetic of the soundness/rigidity
frontier. B j is the false-claim survival probability for a suffix of
j rounds, scaled by a common denominator times q-1. K uses the common
denominator alone. The field and probability semantics are in R207.md. -/
namespace RiemannR207

theorem suffix_telescoping (m K : Nat) (B : Nat → Nat)
    (h : ∀ i, i < m → B (i+1) + K ≤ B i) :
    B m + m * K ≤ B 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp := ih (fun i hi => h i (by omega))
    have hs := h m (by omega)
    rw [Nat.succ_mul]
    omega

/-- At least m*K loss on the scaled survival axis. -/
theorem misothy_frontier_lower (m c D K : Nat) (B : Nat → Nat)
    (h0 : B 0 = c * D)
    (h : ∀ i, i < m → B (i+1) + K ≤ B i) :
    B m + m * K ≤ c * D := by
  simpa [h0] using suffix_telescoping m K B h

/-- For m+1 rounds, the first-round probability cannot exceed one.
Together with the suffix losses this gives the maximum rigidity. -/
theorem misothy_max_rigidity (m c D K : Nat) (B : Nat → Nat)
    (h0 : B 0 = c * D)
    (h : ∀ i, i < m → B (i+1) + K ≤ B i)
    (hfirst : c * K ≤ B m) :
    (c + m) * K ≤ c * D := by
  have ht := misothy_frontier_lower m c D K B h0 h
  rw [Nat.add_mul]
  omega

/-- The arithmetic frontier is attained by a linear suffix sequence. -/
theorem misothy_frontier_attained (m c D K : Nat)
    (hc : 1 ≤ c) (h : (c + m) * K ≤ c * D) :
    ∃ B : Nat → Nat,
      B 0 = c * D ∧
      (∀ j, j < m+1 → B (j+1) + K = B j) ∧
      c * K ≤ B m ∧ B (m+1) + (m+1) * K = c * D := by
  have htotal : (m+1) * K ≤ c * D :=
    Nat.le_trans (Nat.mul_le_mul_right K (by omega : m+1 ≤ c+m)) h
  refine ⟨fun j => c * D - j * K, by simp, ?_, ?_, ?_⟩
  · intro j hj
    have hj' : (j+1) * K ≤ c * D :=
      Nat.le_trans (Nat.mul_le_mul_right K (by omega : j+1 ≤ m+1)) htotal
    change c * D - (j+1) * K + K = c * D - j * K
    rw [Nat.succ_mul] at hj' ⊢
    omega
  · change c * K ≤ c * D - m * K
    rw [Nat.add_mul] at h
    omega
  · change c * D - (m+1) * K + (m+1) * K = c * D
    omega

end RiemannR207

#print axioms RiemannR207.suffix_telescoping
#print axioms RiemannR207.misothy_frontier_lower
#print axioms RiemannR207.misothy_max_rigidity
#print axioms RiemannR207.misothy_frontier_attained
