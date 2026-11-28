import R243

namespace RiemannR248Frontier
open Finset RiemannR243
open scoped BigOperators
noncomputable section
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Lagrangian of the first dishonest message stopping problem.
At a leaf the prover has no more opportunity to deviate. -/
def stopValue (lam : ℝ) : {m : ℕ} → Tree F m → ℝ
  | _, .leaf => 0
  | _, .node μ child =>
    min (firstCost μ child-lam) (∑ r, μ r*stopValue lam (child r))

theorem first_le_one {m : ℕ} (μ : F → ℝ) (child : F → Tree F m)
    (ht : Valid (.node μ child)) : firstCost μ child  ≤  1 := by
  obtain ⟨hμ,hs,hc⟩ := ht
  have hn : ∀ r, 0  ≤  μ r*score (child r) :=
    fun r => mul_nonneg (hμ r) (score_bounds (child r) (hc r)).1
  have hsum : (∑ r, μ r*score (child r))  ≤  1 := by
    rw [← hs]
    exact Finset.sum_le_sum (fun r _ => mul_le_of_le_one_right (hμ r) (score_bounds (child r) (hc r)).2)
  have he : firstCost μ child + μ 0*score (child 0) = ∑ r, μ r*score (child r) :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  linarith [hn 0]

theorem stop_lower (h2 : (2:F)  ≠  0) (lam : ℝ) {m : ℕ}
    (t : Tree F m) (ht : Valid t) (p : Plan F m) :
    stopValue lam t  ≤  risk t p 0-lam*deviation t p 0 := by
  induction t with
  | leaf => cases p; simp [stopValue,risk,deviation]
  | node μ child ih =>
    cases p with
    | abort =>
      change min (firstCost μ child-lam) _  ≤  1-lam*1
      have hh := first_le_one μ child ht
      linarith [min_le_left (firstCost μ child-lam) (∑ r, μ r*stopValue lam (child r))]
    | send b ps =>
      by_cases hb : b=0
      · subst b
        simp only [risk,deviation,step,zero_div,zero_mul,add_zero,true_and,if_pos rfl,if_true]
        change min (firstCost μ child-lam) (∑ r, μ r*stopValue lam (child r))  ≤  _
        apply (min_le_right _ _).trans
        rw [Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_le_sum
        intro r _
        have hh := mul_le_mul_of_nonneg_left (ih r (ht.2.2 r) (ps r)) (ht.1 r)
        convert hh using 1 <;> ring
      · have hh := first_deviation_lower h2 μ child ht b hb ps
        simp only [deviation,hb,and_false,if_false,mul_one]
        exact (min_le_left _ _).trans (sub_le_sub_right hh _)

theorem stop_attain (h2 : (2:F)  ≠  0) (lam : ℝ) {m : ℕ}
    (t : Tree F m) (ht : Valid t) :
    ∃ p : Plan F m, risk t p 0-lam*deviation t p 0=stopValue lam t := by
  induction t with
  | leaf => exact ⟨.leaf,by simp [risk,deviation,stopValue]⟩
  | node μ child ih =>
    let a := firstCost μ child-lam
    let b := ∑ r, μ r*stopValue lam (child r)
    by_cases h : a ≤ b
    · obtain ⟨p,hp,hd⟩ := first_deviation_attain h2 μ child ht
      refine ⟨p,?_⟩
      change _=min a b
      rw [min_eq_left h,hp,hd,mul_one]
    · have he : ∀ r, ∃ p : Plan F _, risk (child r) p 0-lam*deviation (child r) p 0=stopValue lam (child r) :=
        fun r => ih r (ht.2.2 r)
      choose ps hp using he
      refine ⟨.send 0 ps,?_⟩
      change _=min a b
      rw [min_eq_right (le_of_not_ge h)]
      simp only [risk,deviation,step,zero_div,zero_mul,add_zero,true_and,if_pos rfl,if_true]
      unfold b
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rw [← hp r]
      ring

/-- Exact support function for all attainable rejection/deviation pairs. -/
theorem dual_exact (h2 : (2:F)  ≠  0) (lam : ℝ) {m : ℕ}
    (t : Tree F m) (ht : Valid t) :
    (∀ p : Plan F m, stopValue lam t ≤ risk t p 0-lam*deviation t p 0) ∧
    ∃ p : Plan F m, risk t p 0-lam*deviation t p 0=stopValue lam t :=
  ⟨stop_lower h2 lam t ht,stop_attain h2 lam t ht⟩

theorem stop_nonpos (lam : ℝ) {m : ℕ} (t : Tree F m) (ht : Valid t) :
    stopValue lam t  ≤  0 := by
  induction t with
  | leaf => simp [stopValue]
  | node μ child ih =>
    change min _ (∑ r, μ r*stopValue lam (child r)) ≤ 0
    exact (min_le_right _ _).trans (Finset.sum_nonpos (fun r _ =>
      mul_nonpos_of_nonneg_of_nonpos (ht.1 r) (ih r (ht.2.2 r))))

/-- Finite private randomization: the exact same support inequality
holds for any distribution on deterministic plans. -/
theorem mixture_lower (h2 : (2:F)  ≠  0) (lam : ℝ) {m : ℕ}
    (t : Tree F m) (ht : Valid t)
    {A : Type*} [Fintype A] (p : A → Plan F m) (ν : A → ℝ)
    (hn : ∀ a, 0 ≤ ν a) (hs : (∑ a, ν a)=1) :
    stopValue lam t ≤ (∑ a, ν a*risk t (p a) 0)-lam*(∑ a, ν a*deviation t (p a) 0) := by
  calc
    _ = ∑ a, ν a*stopValue lam t := by rw [← Finset.sum_mul,hs,one_mul]
    _  ≤  ∑ a, ν a*(risk t (p a) 0-lam*deviation t (p a) 0) :=
      Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (stop_lower h2 lam t ht (p a)) (hn a))
    _ = _ := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      ring

end
end RiemannR248Frontier

#print axioms RiemannR248Frontier.first_le_one
#print axioms RiemannR248Frontier.stop_lower
#print axioms RiemannR248Frontier.stop_attain
#print axioms RiemannR248Frontier.dual_exact
#print axioms RiemannR248Frontier.stop_nonpos
#print axioms RiemannR248Frontier.mixture_lower
