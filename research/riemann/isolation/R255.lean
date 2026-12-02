import Mathlib
open scoped BigOperators
namespace RiemannR255

section Projection
variable {K I P Q : Type} [Field K] [Fintype I] [DecidableEq I]
  [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]

theorem affine_projection_iff (M : P →ₗ[K] Q) (c : Q) (v : I → Q) :
    (∀ x : I → Bool, ∃ p : P, M p = c + ∑ i, (if x i then (1:K) else 0) • v i) ↔
      ∃ p0 : P, ∃ ps : I → P, M p0 = c ∧ ∀ i, M (ps i) = v i := by
  classical
  constructor
  · intro h
    obtain ⟨p0,h0⟩ := h (fun _ => false)
    simp at h0
    have hh : ∀ i : I, ∃ p : P, M p = v i := by
      intro i
      obtain ⟨p,hp⟩ := h (fun j => decide (j = i))
      have hs : (∑ j : I, (if decide (j = i) then (1:K) else 0) • v j) = v i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j hj hn
          simp [hn]
        · simp
      rw [hs] at hp
      exact ⟨p-p0, by rw [map_sub,hp,h0]; abel⟩
    choose ps hps using hh
    exact ⟨p0,ps,h0,hps⟩
  · rintro ⟨p0,ps,h0,hps⟩ x
    refine ⟨p0 + ∑ i, (if x i then (1:K) else 0) • ps i, ?_⟩
    simp only [map_add,map_sum,map_smul,h0,hps]
end Projection

inductive Plan where
  | stop
  | step (inc stay : Plan)
def height : Plan → Nat
  | .stop => 0
  | .step p q => 1 + max (height p) (height q)
def pay (a b d : Nat → ℚ) (r : Nat) : Plan → ℚ
  | .stop => 0
  | .step p q => d r + a r * pay a b d (r+1) p + b r * pay a b d r q
def V (a b d : Nat → ℚ) : Nat → Nat → ℚ
  | 0, _ => 0
  | h+1, r => d r + a r * V a b d h (r+1) + b r * V a b d h r
def fullPlan : Nat → Plan
  | 0 => .stop
  | h+1 => .step (fullPlan h) (fullPlan h)

theorem V_nonneg (a b d : Nat → ℚ) (ha : ∀ r, 0 ≤ a r)
    (hb : ∀ r, 0 ≤ b r) (hd : ∀ r, 0 ≤ d r) (h r : Nat) :
    0 ≤ V a b d h r := by
  induction h generalizing r with
  | zero => simp [V]
  | succ h ih =>
    simp only [V]
    exact add_nonneg (add_nonneg (hd r) (mul_nonneg (ha r) (ih (r+1))))
      (mul_nonneg (hb r) (ih r))

theorem V_monotone (a b d : Nat → ℚ) (ha : ∀ r, 0 ≤ a r)
    (hb : ∀ r, 0 ≤ b r) (hd : ∀ r, 0 ≤ d r) (h r : Nat) :
    V a b d h r ≤ V a b d (h+1) r := by
  induction h generalizing r with
  | zero => exact V_nonneg a b d ha hb hd 1 r
  | succ h ih =>
    change d r + a r * V a b d h (r+1) + b r * V a b d h r ≤
      d r + a r * V a b d (h+1) (r+1) + b r * V a b d (h+1) r
    exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left (ih (r+1)) (ha r)) (d r))
      (mul_le_mul_of_nonneg_left (ih r) (hb r))

theorem plan_le (a b d : Nat → ℚ) (ha : ∀ r, 0 ≤ a r)
    (hb : ∀ r, 0 ≤ b r) (hd : ∀ r, 0 ≤ d r) (p : Plan)
    (h r : Nat) (hh : height p ≤ h) :
    pay a b d r p ≤ V a b d h r := by
  induction p generalizing h r with
  | stop => exact V_nonneg a b d ha hb hd h r
  | step p q ihp ihq =>
    cases h with
    | zero => simp [height] at hh
    | succ h =>
      have hp : height p ≤ h := by simp only [height] at hh; omega
      have hq : height q ≤ h := by simp only [height] at hh; omega
      simp only [pay,V]
      exact add_le_add (add_le_add_right (mul_le_mul_of_nonneg_left (ihp h (r+1) hp) (ha r)) (d r))
        (mul_le_mul_of_nonneg_left (ihq h r hq) (hb r))

theorem full_height (h : Nat) : height (fullPlan h) = h := by
  induction h with
  | zero => rfl
  | succ h ih => simp [fullPlan,height,ih,Nat.add_comm]

theorem full_attain (a b d : Nat → ℚ) (h r : Nat) :
    pay a b d r (fullPlan h) = V a b d h r := by
  induction h generalizing r with
  | zero => rfl
  | succ h ih => simp [fullPlan,pay,V,ih]

theorem fixed_gap (a b d v : Nat → ℚ) (ha : ∀ r, 0 ≤ a r)
    (hb : ∀ r, 0 ≤ b r) (hs : ∀ r, a r + b r ≤ 1/2)
    (hv : ∀ r, 0 ≤ v r) (hv1 : ∀ r, v r ≤ 1)
    (hf : ∀ r, v r = d r + a r * v (r+1) + b r * v r)
    (h r : Nat) : 0 ≤ v r - V a b d h r ∧
      v r - V a b d h r ≤ (1/2:ℚ)^h := by
  induction h generalizing r with
  | zero => simpa [V] using And.intro (hv r) (hv1 r)
  | succ h ih =>
    have e : v r - V a b d (h+1) r =
        a r * (v (r+1) - V a b d h (r+1)) +
        b r * (v r - V a b d h r) := by
      simp only [V]
      linear_combination hf r
    rw [e]
    constructor
    · exact add_nonneg (mul_nonneg (ha r) (ih (r+1)).1) (mul_nonneg (hb r) (ih r).1)
    · calc
        _ ≤ (a r + b r) * (1/2:ℚ)^h := by
          rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left (ih (r+1)).2 (ha r))
            (mul_le_mul_of_nonneg_left (ih r).2 (hb r))
        _ ≤ (1/2:ℚ) * (1/2:ℚ)^h :=
          mul_le_mul_of_nonneg_right (hs r) (by positivity)
        _ = (1/2:ℚ)^(h+1) := by rw [pow_succ]; ring

def inc (p c z : ℚ) := (p-z)*c/(2*p*c)
def stay (p c z : ℚ) := z/(2*p*c)
def hit (p c z : ℚ) := z*(c-1)/(2*p*c)

theorem mass_half (p c z : ℚ) (hp : p ≠ 0) (hc : c ≠ 0) :
    inc p c z + stay p c z + hit p c z = 1/2 := by
  unfold inc stay hit
  field_simp
  <;> ring

theorem terminal_value (p c : ℚ) (hp : p ≠ 0) (hc : c ≠ 0)
    (h2 : 2*c-1 ≠ 0) :
    (c-1)/(2*c-1) =
      hit p c p + inc p c p * ((c-1)/(2*c-1)) +
      stay p c p * ((c-1)/(2*c-1)) := by
  have h3 : -1+c*2 ≠ 0 := by intro h; apply h2; linarith
  have hi : (-1+c*2)*(-1+c*2)⁻¹ = 1 := mul_inv_cancel₀ h3
  unfold hit inc stay
  field_simp [hp,hc,h2,h3]
  ring_nf
  linear_combination (c-1)*hi

end RiemannR255
#print axioms RiemannR255.affine_projection_iff
#print axioms RiemannR255.V_nonneg
#print axioms RiemannR255.V_monotone
#print axioms RiemannR255.plan_le
#print axioms RiemannR255.full_height
#print axioms RiemannR255.full_attain
#print axioms RiemannR255.fixed_gap
#print axioms RiemannR255.mass_half
#print axioms RiemannR255.terminal_value
