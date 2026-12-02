import Std

/-! R202: standalone constituent lemmas. No Mathlib dependency.
The general complexity claims and finite-field root construction are NOT
fully formalized by this file. No kernel compilation has been observed yet. -/

namespace RiemannR202

def toggle (a b : Bool) : Bool := if a then !b else b

theorem toggle_assoc (a b c : Bool) :
    toggle (toggle a b) c = toggle a (toggle b c) := by
  cases a <;> cases b <;> cases c <;> rfl

-- R68: every two-state transition is a reset or a permutation.
theorem two_state_transition (f : Bool → Bool) :
    (∀ s, f s = f false) ∨ (∀ s, f s = toggle s (f false)) := by
  cases h0 : f false <;> cases h1 : f true
  · left; intro s; cases s <;> simp [h0, h1]
  · right; intro s; cases s <;> simp [toggle, h0, h1]
  · right; intro s; cases s <;> simp [toggle, h0, h1]
  · left; intro s; cases s <;> simp [h0, h1]

def run : List (Bool → Bool) → Bool → Bool
  | [], s => s
  | f :: fs, s => run fs (f s)

def parity : List (Bool → Bool) → Bool
  | [] => false
  | f :: fs => toggle (f false) (parity fs)

-- R68: a suffix containing only permutations acts by one parity.
theorem permutation_suffix (fs : List (Bool → Bool)) (s : Bool)
    (h : ∀ f ∈ fs, ∀ b, f b = toggle b (f false)) :
    run fs s = toggle s (parity fs) := by
  induction fs generalizing s with
  | nil => cases s <;> rfl
  | cons f fs ih =>
    have hf := h f (by simp)
    have ht : ∀ g ∈ fs, ∀ b, g b = toggle b (g false) := by
      intro g hg
      exact h g (by simp [hg])
    change run fs (f s) = toggle s (toggle (f false) (parity fs))
    rw [ih (f s) ht, hf s, toggle_assoc]

-- R50: the three-point fibre, stated on an arbitrary carrier.
def fiber {A : Type} (o x : A) (a b : Bool) (z : A) : Prop :=
  (a = false ∧ b = false ∧ z = o) ∨
  (a = true ∧ b = false ∧ z = o) ∨
  (a = false ∧ b = true ∧ z = x)

-- The only translation mapping all three points into another such fibre
-- has zero flag shifts, zero final-coordinate shift and identical labels.
theorem three_fiber_rigidity {A : Type} (o x y t : A)
    (shift : A → A → A) (hz : ∀ v, shift v o = v) (a b : Bool)
    (h00 : fiber o y a b t)
    (h10 : fiber o y (!a) b t)
    (h01 : fiber o y a (!b) (shift x t)) :
    a = false ∧ b = false ∧ t = o ∧ x = y := by
  cases a <;> cases b
  · have ht : t = o := by simpa [fiber] using h00
    have hx : shift x t = y := by simpa [fiber] using h01
    exact ⟨rfl, rfl, ht, by simpa [ht, hz] using hx⟩
  · simp [fiber] at h10
  · simp [fiber] at h01
  · simp [fiber] at h00

-- R55: the exact four-clause forcing gadget.
def unitGadget (p a b : Bool) : Bool :=
  (p || a || b) && (p || a || !b) &&
  (p || !a || b) && (p || !a || !b)

theorem unit_gadget_forces_p (p a b : Bool) :
    unitGadget p a b = p := by
  cases p <;> cases a <;> cases b <;> rfl

-- The two premises are the two binary resolutions, and the final one
-- resolves their resulting clauses.
theorem binary_resolution_step (p a : Bool) :
    ((p || a) && (p || !a)) = p := by
  cases p <;> cases a <;> rfl

-- R196: count lower bound for an abstract branching recurrence.
def boundProduct : List Nat → Nat
  | [] => 1
  | b :: bs => b * boundProduct bs

theorem branching_survival_bound (bs : List Nat) (N : Nat → Nat) (c : Nat)
    (h0 : c ≤ N 0)
    (hstep : ∀ i v, bs[i]? = some v → v * N i ≤ N (i + 1)) :
    boundProduct bs * c ≤ N bs.length := by
  induction bs generalizing N c with
  | nil => simpa [boundProduct] using h0
  | cons b bs ih =>
    have hfirst : b * c ≤ N 1 :=
      Nat.le_trans (Nat.mul_le_mul_left b h0) (hstep 0 b rfl)
    have htail : ∀ i v, bs[i]? = some v →
        v * N (i + 1) ≤ N (i + 1 + 1) := by
      intro i v hv
      exact hstep (i + 1) v (by simpa using hv)
    have h := ih (fun i => N (i + 1)) (b * c) hfirst htail
    simpa [boundProduct, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h

-- R197: aggregation over disjoint first-deviation events, using
-- integer transcript counts with one common denominator.
def devCount : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => p.1 + devCount ps

def rejectCount : List (Nat × Nat) → Nat
  | [] => 0
  | p :: ps => p.2 + rejectCount ps

theorem rigidity_aggregation (k : Nat) (ps : List (Nat × Nat))
    (h : ∀ p ∈ ps, k * p.1 ≤ p.2) :
    k * devCount ps ≤ rejectCount ps := by
  induction ps with
  | nil => simp [devCount, rejectCount]
  | cons p ps ih =>
    have hp := h p (by simp)
    have ht : ∀ v ∈ ps, k * v.1 ≤ v.2 := by
      intro v hv
      exact h v (by simp [hv])
    simp only [devCount, rejectCount, Nat.mul_add]
    exact Nat.add_le_add hp (ih ht)

end RiemannR202

#print axioms RiemannR202.toggle_assoc
#print axioms RiemannR202.two_state_transition
#print axioms RiemannR202.permutation_suffix
#print axioms RiemannR202.three_fiber_rigidity
#print axioms RiemannR202.unit_gadget_forces_p
#print axioms RiemannR202.binary_resolution_step
#print axioms RiemannR202.branching_survival_bound
#print axioms RiemannR202.rigidity_aggregation
