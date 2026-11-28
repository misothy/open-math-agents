import Mathlib

/-! Exact Bellman semantics of the degree-one sum-check error game over an
actual field. Verifier probabilities are real, finite and history-dependent.
No axiom about local root counts or the minimizing prover is assumed. -/
namespace RiemannR243
open Finset
open scoped BigOperators
noncomputable section

variable {F : Type*} [Field F]

def step (δ b r : F) : F := δ / 2 + b*r

/-- An affine error in ordinary (not centered) challenge coordinates. -/
def ordinary (a b r : F) : F := a + b*r

theorem endpoint_normalization (h2 : (2:F) ≠ 0) (a b δ : F) :
    ordinary a b 0 + ordinary a b 1 = δ ↔ a = δ/2 - b/2 := by
  unfold ordinary
  constructor
  · intro h
    have hh : a + b/2 = δ/2 := by
      apply (eq_div_iff h2).2
      have hh' : b/2*2=b := div_mul_cancel₀ _ h2
      linear_combination h - hh'
    linear_combination hh
  · intro h
    rw [h]
    field_simp
    <;> ring

/-- Evaluating the unique endpoint-consistent affine error at an
uncentered challenge is exactly the centered error transition. -/
theorem centered_evaluation (a b δ r : F) (ha : a = δ/2-b/2) :
    ordinary a b r = step δ b (r-1/2) := by
  rw [ha]
  unfold ordinary step
  ring

theorem false_at_zero (h2 : (2:F) ≠ 0) {δ : F} (hδ : δ ≠ 0) (b : F) :
    step δ b 0 ≠ 0 := by
  simpa [step] using div_ne_zero hδ h2

theorem root_iff (δ : F) {b : F} (hb : b ≠ 0) (r : F) :
    step δ b r = 0 ↔ r = -(δ/2)/b := by
  unfold step
  constructor
  · intro h
    apply (eq_div_iff hb).2
    linear_combination h
  · intro h
    have hh := (eq_div_iff hb).1 h
    linear_combination hh

theorem true_root (b r : F) (hb : b ≠ 0) :
    step 0 b r = 0 ↔ r = 0 := by
  simp [step,hb]

variable [Fintype F] [DecidableEq F]

def weight (w : F → ℝ) (r : F) : ℝ := if r=0 then 0 else w r

def maxAt (w : F → ℝ) : F :=
  Classical.choose (Finset.exists_max_image (Finset.univ : Finset F) (weight w) ⟨0, Finset.mem_univ _⟩)

theorem maxAt_spec (w : F → ℝ) (r : F) : weight w r ≤ weight w (maxAt w) :=
  (Classical.choose_spec (Finset.exists_max_image (Finset.univ : Finset F)
    (weight w) ⟨0,Finset.mem_univ _⟩)).2 r (Finset.mem_univ _)

def peak (w : F → ℝ) : ℝ := weight w (maxAt w)

theorem peak_nonneg (w : F → ℝ) : 0 ≤ peak w := by
  simpa [peak,weight] using maxAt_spec w 0

theorem weight_le_peak (w : F → ℝ) (r : F) (hr : r ≠ 0) : w r ≤ peak w := by
  simpa [peak,weight,hr] using maxAt_spec w r

theorem peak_le_sum (w : F → ℝ) (hw : ∀ r, 0 ≤ w r) :
    peak w ≤ ∑ r, w r := by
  unfold peak weight
  split
  · exact Finset.sum_nonneg (fun r _ => hw r)
  · exact Finset.single_le_sum (fun r _ => hw r) (Finset.mem_univ _)

def gain (w : F → ℝ) (δ b : F) : ℝ :=
  ∑ r, if step δ b r = 0 then w r else 0

def cost (w : F → ℝ) (δ b : F) : ℝ :=
  ∑ r, if step δ b r = 0 then 0 else w r

theorem cost_eq (w : F → ℝ) (δ b : F) :
    cost w δ b = (∑ r, w r) - gain w δ b := by
  unfold cost gain
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> ring

theorem gain_le_peak (h2 : (2:F) ≠ 0) (w : F → ℝ)
    (δ b : F) (hδ : δ ≠ 0) : gain w δ b ≤ peak w := by
  by_cases hb : b=0
  · subst b
    simpa [gain,step,div_ne_zero hδ h2] using peak_nonneg w
  · have hr : -(δ/2)/b ≠ 0 := div_ne_zero (neg_ne_zero.mpr (div_ne_zero hδ h2)) hb
    have he : gain w δ b = w (-(δ/2)/b) := by
      simp [gain,root_iff δ hb]
    rw [he]
    exact weight_le_peak w _ hr

def bestSlope (w : F → ℝ) (δ : F) : F :=
  if maxAt w = 0 then 0 else -(δ/2)/(maxAt w)

theorem best_gain (h2 : (2:F) ≠ 0) (w : F → ℝ) (δ : F) (hδ : δ ≠ 0) :
    gain w δ (bestSlope w δ) = peak w := by
  by_cases hr : maxAt w = 0
  · simp [bestSlope,hr,gain,step,div_ne_zero hδ h2,peak,weight]
  · have hb : -(δ/2)/(maxAt w) ≠ 0 :=
      div_ne_zero (neg_ne_zero.mpr (div_ne_zero hδ h2)) hr
    have he : ∀ r : F, step δ (bestSlope w δ) r = 0 ↔ r = maxAt w := by
      intro r
      rw [bestSlope,if_neg hr,root_iff δ hb]
      have hroot : -(δ/2)/(-(δ/2)/(maxAt w)) = maxAt w := by
        apply (div_eq_iff hb).2
        field_simp
      rw [hroot]
    simp [gain,he,peak,weight,hr]

theorem local_false_optimum (h2 : (2:F) ≠ 0) (w : F → ℝ)
    (δ : F) (hδ : δ ≠ 0) :
    (∀ b : F, (∑ r, w r) - peak w ≤ cost w δ b) ∧
    cost w δ (bestSlope w δ) = (∑ r, w r) - peak w := by
  constructor
  · intro b
    rw [cost_eq]
    exact sub_le_sub_left (gain_le_peak h2 w δ b hδ) _
  · rw [cost_eq,best_gain h2 w δ hδ]

theorem local_true_deviation (w : F → ℝ) (b : F) (hb : b ≠ 0) :
    cost w 0 b = ∑ r ∈ Finset.univ.erase 0, w r := by
  classical
  unfold cost
  rw [← Finset.sum_filter]
  apply Finset.sum_congr ?_ (fun _ _ => rfl)
  ext r
  simp [true_root b r hb]

/-- Every public challenge history has its own distribution. The depth
index fixes the number of rounds independently of the prover. -/
inductive Tree (F : Type*) : Nat → Type _
  | leaf : Tree F 0
  | node {m : Nat} (μ : F → ℝ) (child : F → Tree F m) : Tree F (m+1)

inductive Plan (F : Type*) : Nat → Type _
  | leaf : Plan F 0
  | abort {m : Nat} : Plan F (m+1)
  | send {m : Nat} (slope : F) (child : F → Plan F m) : Plan F (m+1)

def Valid : {m : Nat} → Tree F m → Prop
  | _, .leaf => True
  | _, .node μ child => (∀ r, 0 ≤ μ r) ∧ (∑ r, μ r) = 1 ∧ ∀ r, Valid (child r)

def risk : {m : Nat} → Tree F m → Plan F m → F → ℝ
  | _, .leaf, .leaf, δ => if δ=0 then 0 else 1
  | _, .node _ _, .abort, _ => 1
  | _, .node μ child, .send b p, δ => ∑ r, μ r * risk (child r) (p r) (step δ b r)

def score : {m : Nat} → Tree F m → ℝ
  | _, .leaf => 1
  | _, .node μ child =>
    (∑ r, μ r * score (child r)) - peak (fun r => μ r * score (child r))

def target {m : Nat} (t : Tree F m) (δ : F) : ℝ :=
  if δ=0 then 0 else score t

def optPlan : {m : Nat} → Tree F m → F → Plan F m
  | _, .leaf, _ => .leaf
  | _, .node μ child, δ =>
    let b := if δ=0 then 0 else bestSlope (fun r => μ r * score (child r)) δ
    .send b (fun r => optPlan (child r) (step δ b r))

theorem score_bounds {m : Nat} (t : Tree F m) (ht : Valid t) :
    0 ≤ score t ∧ score t ≤ 1 := by
  induction t with
  | leaf => simp [score]
  | node μ child ih =>
    obtain ⟨hμ,hs,hc⟩ := ht
    let w := fun r => μ r * score (child r)
    have hw : ∀ r, 0 ≤ w r := fun r => mul_nonneg (hμ r) (ih r (hc r)).1
    have hsum : (∑ r, w r) ≤ 1 := by
      rw [← hs]
      exact Finset.sum_le_sum (fun r _ => mul_le_of_le_one_right (hμ r) (ih r (hc r)).2)
    change 0 ≤ (∑ r,w r)-peak w ∧ (∑ r,w r)-peak w ≤ 1
    exact ⟨sub_nonneg.mpr (peak_le_sum w hw), by linarith [peak_nonneg w]⟩

theorem risk_nonneg {m : Nat} (t : Tree F m) (ht : Valid t)
    (p : Plan F m) (δ : F) : 0 ≤ risk t p δ := by
  induction t generalizing δ with
  | leaf => cases p; simp [risk]; split_ifs <;> norm_num
  | node μ child ih =>
    obtain ⟨hμ,_,hc⟩ := ht
    cases p with
    | abort => simp [risk]
    | send b ps =>
      exact Finset.sum_nonneg (fun r _ => mul_nonneg (hμ r) (ih r (hc r) (ps r) (step δ b r)))

/-- The expected continuation optimum is exactly the finite local cost;
this equation performs the state/error-to-weight bridge. -/
theorem continuation_cost {m : Nat} (μ : F → ℝ) (child : F → Tree F m)
    (δ b : F) :
    (∑ r, μ r * target (child r) (step δ b r)) =
      cost (fun r => μ r * score (child r)) δ b := by
  unfold target cost
  apply Finset.sum_congr rfl
  intro r _
  split_ifs <;> simp

/-- Every deterministic prover, including immediate rejection on an
invalid message, is bounded below by the Bellman optimum. -/
theorem risk_lower (h2 : (2:F) ≠ 0) {m : Nat} (t : Tree F m)
    (ht : Valid t) (p : Plan F m) (δ : F) :
    target t δ ≤ risk t p δ := by
  induction t generalizing δ with
  | leaf => cases p; simp [target,score,risk]
  | node μ child ih =>
    have hv := ht
    obtain ⟨hμ,hs,hc⟩ := ht
    by_cases hδ : δ=0
    · simpa [target,hδ] using risk_nonneg (.node μ child) hv p δ
    cases p with
    | abort => simpa [target,hδ,risk] using (score_bounds (.node μ child) hv).2
    | send b ps =>
      let w := fun r => μ r * score (child r)
      rw [target,if_neg hδ]
      change (∑ r,w r)-peak w ≤ ∑ r, μ r * risk (child r) (ps r) (step δ b r)
      calc
        _ ≤ cost w δ b := (local_false_optimum h2 w δ hδ).1 b
        _ = ∑ r, μ r * target (child r) (step δ b r) :=
          (continuation_cost μ child δ b).symm
        _ ≤ _ := Finset.sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left
          (ih r (hc r) (ps r) (step δ b r)) (hμ r))

/-- The explicit adaptive plan attains the optimum for every entering
error, including honest recovery when the error has become zero. -/
theorem risk_attain (h2 : (2:F) ≠ 0) {m : Nat} (t : Tree F m)
    (ht : Valid t) (δ : F) : risk t (optPlan t δ) δ = target t δ := by
  induction t generalizing δ with
  | leaf => simp [optPlan,risk,target,score]
  | node μ child ih =>
    obtain ⟨hμ,hs,hc⟩ := ht
    let w := fun r => μ r * score (child r)
    by_cases hδ : δ=0
    · subst δ
      simp only [optPlan,if_pos rfl,risk,step,zero_div,zero_mul,add_zero,target]
      have hz : ∀ r, risk (child r) (optPlan (child r) 0) 0 = 0 := by
        intro r
        simpa [target] using ih r (hc r) 0
      simp [hz]
    · simp only [optPlan,if_neg hδ,risk,target]
      change (∑ r, μ r * risk (child r) (optPlan (child r) (step δ (bestSlope w δ) r))
        (step δ (bestSlope w δ) r)) = (∑ r,w r)-peak w
      calc
        _ = ∑ r, μ r * target (child r) (step δ (bestSlope w δ) r) := by
          apply Finset.sum_congr rfl
          intro r _
          rw [ih r (hc r)]
        _ = cost w δ (bestSlope w δ) := continuation_cost μ child δ _
        _ = _ := (local_false_optimum h2 w δ hδ).2

/-- Main actual-game theorem: the false-claim rejection optimum is
attained and is independent of the particular nonzero entering error. -/
theorem exact_rejection (h2 : (2:F) ≠ 0) {m : Nat} (t : Tree F m)
    (ht : Valid t) (δ : F) (hδ : δ ≠ 0) :
    (∀ p : Plan F m, score t ≤ risk t p δ) ∧
    ∃ p : Plan F m, risk t p δ = score t := by
  exact ⟨fun p => by simpa [target,hδ] using risk_lower h2 t ht p δ,
    ⟨optPlan t δ,by simpa [target,hδ] using risk_attain h2 t ht δ⟩⟩

end
end RiemannR243

#print axioms RiemannR243.endpoint_normalization
#print axioms RiemannR243.centered_evaluation
#print axioms RiemannR243.root_iff
#print axioms RiemannR243.local_false_optimum
#print axioms RiemannR243.local_true_deviation
#print axioms RiemannR243.score_bounds
#print axioms RiemannR243.continuation_cost
#print axioms RiemannR243.risk_lower
#print axioms RiemannR243.risk_attain
#print axioms RiemannR243.exact_rejection
