import R247

namespace RiemannR249
open Finset RiemannR243 RiemannR247
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Probability of reaching a nonterminal minimum-cost deviation node. -/
def cover (K : ℝ) : {m : ℕ} → Tree F m → ℝ
  | _, .leaf => 0
  | _, .node μ child =>
    if firstCost μ child=K then 1 else ∑ r, μ r*cover K (child r)

theorem deviation_bounds {m : ℕ} (t : Tree F m) (ht : Valid t)
    (p : Plan F m) (δ : F) : 0 ≤ deviation t p δ ∧ deviation t p δ ≤ 1 := by
  induction t generalizing δ with
  | leaf => cases p; simp [deviation]
  | node μ child ih =>
    cases p with
    | abort => simp [deviation]
    | send b ps =>
      by_cases h : δ=0 ∧ b=0
      · simp only [deviation,if_pos h]
        constructor
        · exact Finset.sum_nonneg (fun r _ => mul_nonneg (ht.1 r) (ih r (ht.2.2 r) (ps r) _).1)
        · rw [← ht.2.1]
          exact Finset.sum_le_sum (fun r _ => mul_le_of_le_one_right (ht.1 r) (ih r (ht.2.2 r) (ps r) _).2)
      · simp [deviation,h]

theorem first_le_u {K : ℝ} (hK : 0 ≤ K) {m : ℕ}
    (μ : F → ℝ) (child : F → Tree F m)
    (ht : Valid (.node μ child)) (hr : RigidAt K (.node μ child)) :
    firstCost μ child ≤ u (F:=F) K m := by
  have hn : ∀ r, 0 ≤ μ r*score (child r) :=
    fun r => mul_nonneg (ht.1 r) (score_bounds (child r) (ht.2.2 r)).1
  have he : firstCost μ child+μ 0*score (child 0)=∑ r, μ r*score (child r) :=
    Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have hs : (∑ r, μ r*score (child r)) ≤ u (F:=F) K m := by
    calc
      _ ≤ ∑ r, μ r*u (F:=F) K m := by
        apply Finset.sum_le_sum
        intro r _
        have hh := child_deficit_mass hK μ child ht hr r
        change 0 ≤ μ r*(u (F:=F) K m-score (child r)) at hh
        linarith
      _ = _ := by rw [← Finset.sum_mul,ht.2.1,one_mul]
  linarith [hn 0]

theorem root_gap {K : ℝ} (hK : 0 ≤ K) {m : ℕ}
    (μ : F → ℝ) (child : F → Tree F m)
    (ht : Valid (.node μ child)) (hr : RigidAt K (.node μ child)) :
    firstCost μ child-K ≤ cSize (F:=F)*deficit K (.node μ child) := by
  have hh := first_le_peak μ child
  have hc : cSize (F:=F)*(K/cSize (F:=F))=K := by field_simp [cSize_pos.ne']
  have he : firstCost μ child-K ≤ cSize (F:=F)*excess K μ child := by
    unfold excess
    rw [mul_sub,hc]
    linarith
  have hn : 0 ≤ ∑ r, μ r*deficit K (child r) :=
    Finset.sum_nonneg (fun r _ => child_deficit_mass hK μ child ht hr r)
  have hd : excess K μ child ≤ deficit K (.node μ child) := by
    rw [slack_node K μ child ht.2.1]
    change excess K μ child ≤ excess K μ child+∑ r, μ r*deficit K (child r)
    linarith
  exact he.trans (mul_le_mul_of_nonneg_left hd cSize_pos.le)

theorem cover_bounds (K : ℝ) {m : ℕ} (t : Tree F m) (ht : Valid t) :
    0 ≤ cover K t ∧ cover K t ≤ 1 := by
  induction t with
  | leaf => simp [cover]
  | node μ child ih =>
    by_cases h : firstCost μ child=K
    · simp [cover,h]
    · simp only [cover,if_neg h]
      constructor
      · exact Finset.sum_nonneg (fun r _ => mul_nonneg (ht.1 r) (ih r (ht.2.2 r)).1)
      · rw [← ht.2.1]
        exact Finset.sum_le_sum (fun r _ => mul_le_of_le_one_right (ht.1 r) (ih r (ht.2.2 r)).2)

/-- First hit of a minimum-cost history attains the largest candidate
mass with zero excess above the rigidity line. -/
theorem cover_attain (h2 : (2:F) ≠ 0) (K : ℝ) {m : ℕ}
    (t : Tree F m) (ht : Valid t) :
    ∃ p : Plan F m, deviation t p 0=cover K t ∧ risk t p 0=K*cover K t := by
  induction t with
  | leaf => exact ⟨.leaf,by simp [cover,deviation,risk]⟩
  | node μ child ih =>
    by_cases h : firstCost μ child=K
    · obtain ⟨p,hp,hd⟩ := first_deviation_attain h2 μ child ht
      refine ⟨p,?_,?_⟩
      · rw [hd]; simp [cover,h]
      · rw [hp,h]; simp [cover,h]
    · have he : ∀ r, ∃ p : Plan F _, deviation (child r) p 0=cover K (child r) ∧
          risk (child r) p 0=K*cover K (child r) := fun r => ih r (ht.2.2 r)
      choose ps hp using he
      refine ⟨.send 0 ps,?_,?_⟩
      · simp only [deviation,step,zero_div,zero_mul,add_zero,true_and,if_pos rfl,if_true,cover,if_neg h]
        exact Finset.sum_congr rfl (fun r _ => by rw [(hp r).1])
      · simp only [risk,step,zero_div,zero_mul,add_zero,cover,if_neg h]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [(hp r).2]
        ring

/-- An elementary weighted equality lemma, including zero-weight terms. -/
theorem zero_weighted_gaps {A : Type*} [Fintype A]
    (w g : A → ℝ) (hw : ∀ r, 0 ≤ w r)
    (hg : ∀ r, 0 < w r → 0 ≤ g r)
    (hs : (∑ r, w r*g r)=0) (r : A) (hp : 0 < w r) : g r=0 := by
  have hn : ∀ i, 0 ≤ w i*g i := by
    intro i
    by_cases hi : 0 < w i
    · exact mul_nonneg (hw i) (hg i hi)
    · have hz : w i=0 := le_antisymm (le_of_not_gt hi) (hw i)
      simp [hz]
  have hle : w r*g r ≤ ∑ i, w i*g i :=
    Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ r)
  rw [hs] at hle
  exact (mul_eq_zero.mp (le_antisymm hle (hn r))).resolve_left hp.ne'

theorem cover_upper (h2 : (2:F) ≠ 0) {K : ℝ} (hK : 0 ≤ K) (h1 : K ≤ 1)
    {m : ℕ} (t : Tree F m) (ht : Valid t) (hr : RigidAt K t)
    (p : Plan F m) (he : risk t p 0=K*deviation t p 0) :
    deviation t p 0 ≤ cover K t := by
  induction t with
  | leaf => cases p; simp [deviation,cover]
  | @node j μ child ih =>
    by_cases hc : firstCost μ child=K
    · simpa only [cover,if_pos hc] using (deviation_bounds (.node μ child) ht p 0).2
    · have hlt : K < firstCost μ child := lt_of_le_of_ne hr.1 (Ne.symm hc)
      cases p with
      | abort =>
        have hk : K=1 := by simpa [risk,deviation,eq_comm] using he
        have hu := first_le_u hK μ child ht hr
        have hb : u (F:=F) K j ≤ 1 := by
          unfold u
          exact sub_le_self _ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hK) cSize_pos.le)
        linarith
      | send b ps =>
        by_cases hb : b=0
        · subst b
          simp only [risk,deviation,step,zero_div,zero_mul,add_zero,true_and,if_pos rfl,if_true] at he ⊢
          have hg : (∑ r, μ r*(risk (child r) (ps r) 0-K*deviation (child r) (ps r) 0))=0 := by
            simp only [mul_sub,Finset.sum_sub_distrib]
            have hh : (∑ r, μ r*(K*deviation (child r) (ps r) 0))=
                K*(∑ r, μ r*deviation (child r) (ps r) 0) := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl (fun r _ => by ring)
            rw [hh,he,sub_self]
          have hn : ∀ r, 0 < μ r → 0 ≤ risk (child r) (ps r) 0-K*deviation (child r) (ps r) 0 :=
            fun r hp => sub_nonneg.mpr (rigidity_sufficient h2 h1 (child r) (ht.2.2 r) (hr.2 r hp) (ps r))
          rw [cover,if_neg hc]
          apply Finset.sum_le_sum
          intro r _
          by_cases hp : 0 < μ r
          · have hh := sub_eq_zero.mp (zero_weighted_gaps μ _ ht.1 hn hg r hp)
            exact mul_le_mul_of_nonneg_left (ih r (ht.2.2 r) (hr.2 r hp) (ps r) hh) (ht.1 r)
          · have hz : μ r=0 := le_antisymm (le_of_not_gt hp) (ht.1 r)
            simp [hz]
        · have hh := first_deviation_lower h2 μ child ht b hb ps
          simp only [deviation,hb,and_false,if_false,mul_one] at he
          linarith

/-- Every mass up to the exact coverage is realized by a mixture of
honest play and one deterministic first-hit strategy. -/
theorem line_attain (h2 : (2:F) ≠ 0) (K : ℝ) {m : ℕ}
    (t : Tree F m) (ht : Valid t) (α : ℝ) (ha : 0 ≤ α) (hb : α ≤ cover K t) :
    ∃ (p : Plan F m) (θ : ℝ), 0 ≤ θ ∧ θ ≤ 1 ∧
      θ*deviation t p 0=α ∧ θ*risk t p 0=K*α := by
  obtain ⟨p,hd,hp⟩ := cover_attain h2 K t ht
  by_cases hz : cover K t=0
  · have he : α=0 := le_antisymm (hz ▸ hb) ha
    exact ⟨p,0,by simp [he]⟩
  · have hpos : 0 < cover K t := lt_of_le_of_ne (cover_bounds K t ht).1 (Ne.symm hz)
    refine ⟨p,α/cover K t,div_nonneg ha hpos.le,(div_le_one hpos).2 hb,?_,?_⟩
    · rw [hd,div_mul_cancel₀ _ hz]
    · rw [hp]
      calc
        _ = K*(α/cover K t*cover K t) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hz]

/-- Arbitrary finite mixtures cannot achieve equality on the rigidity
line beyond the first-hit coverage. -/
theorem line_mixture_upper (h2 : (2:F) ≠ 0) {K : ℝ} (hK : 0 ≤ K) (h1 : K ≤ 1)
    {m : ℕ} (t : Tree F m) (ht : Valid t) (hr : RigidAt K t)
    {A : Type*} [Fintype A] (p : A → Plan F m) (w : A → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hs : (∑ a,w a)=1)
    (he : (∑ a,w a*risk t (p a) 0)=K*(∑ a,w a*deviation t (p a) 0)) :
    (∑ a,w a*deviation t (p a) 0) ≤ cover K t := by
  have hg : (∑ a,w a*(risk t (p a) 0-K*deviation t (p a) 0))=0 := by
    simp only [mul_sub,Finset.sum_sub_distrib]
    have hh : (∑ a,w a*(K*deviation t (p a) 0))=K*(∑ a,w a*deviation t (p a) 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun a _ => by ring)
    rw [hh,he,sub_self]
  have hn : ∀ a, 0 < w a → 0 ≤ risk t (p a) 0-K*deviation t (p a) 0 :=
    fun a _ => sub_nonneg.mpr (rigidity_sufficient h2 h1 t ht hr (p a))
  calc
    _ ≤ ∑ a,w a*cover K t := by
      apply Finset.sum_le_sum
      intro a _
      by_cases hp : 0 < w a
      · have hh := sub_eq_zero.mp (zero_weighted_gaps w _ hw hn hg a hp)
        exact mul_le_mul_of_nonneg_left (cover_upper h2 hK h1 t ht hr (p a) hh) (hw a)
      · have hz : w a=0 := le_antisymm (le_of_not_gt hp) (hw a)
        simp [hz]
    _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

/-- Explicit two-plan upper-bound witness for every prescribed mass. -/
theorem gap_attain (h2 : (2:F) ≠ 0) {K : ℝ} (hK : 0 ≤ K) {m : ℕ}
    (μ : F → ℝ) (child : F → Tree F m) (ht : Valid (.node μ child))
    (hr : RigidAt K (.node μ child)) (α : ℝ) (ha : 0 ≤ α) :
    ∃ p : Plan F (m+1), deviation (.node μ child) p 0=1 ∧
      α*risk (.node μ child) p 0-K*α ≤ cSize (F:=F)*α*deficit K (.node μ child) := by
  obtain ⟨p,hp,hd⟩ := first_deviation_attain h2 μ child ht
  refine ⟨p,hd,?_⟩
  rw [hp]
  have hh := mul_le_mul_of_nonneg_left (root_gap hK μ child ht hr) ha
  calc
    _ = α*(firstCost μ child-K) := by ring
    _ ≤ α*(cSize (F:=F)*deficit K (.node μ child)) := hh
    _ = _ := by ring

/-- At maximum feasible rigidity the entire minimum frontier is linear,
even when the false-claim score is suboptimal. -/
theorem endpoint_line (h2 : (2:F) ≠ 0) {K : ℝ} (hK : 0 ≤ K) {m : ℕ}
    (μ : F → ℝ) (child : F → Tree F m) (ht : Valid (.node μ child))
    (hr : RigidAt K (.node μ child)) (hU : u (F:=F) K m=K) :
    cover K (.node μ child)=1 ∧ ∃ p : Plan F (m+1),
      deviation (.node μ child) p 0=1 ∧ risk (.node μ child) p 0=K := by
  have hc : firstCost μ child=K := le_antisymm ((first_le_u hK μ child ht hr).trans hU.le) hr.1
  obtain ⟨p,hp,hd⟩ := first_deviation_attain h2 μ child ht
  exact ⟨by simp [cover,hc],p,hd,hp.trans hc⟩

end
end RiemannR249

#print axioms RiemannR249.deviation_bounds
#print axioms RiemannR249.first_le_u
#print axioms RiemannR249.root_gap
#print axioms RiemannR249.cover_bounds
#print axioms RiemannR249.cover_attain
#print axioms RiemannR249.zero_weighted_gaps
#print axioms RiemannR249.cover_upper
#print axioms RiemannR249.line_attain
#print axioms RiemannR249.line_mixture_upper
#print axioms RiemannR249.gap_attain
#print axioms RiemannR249.endpoint_line
