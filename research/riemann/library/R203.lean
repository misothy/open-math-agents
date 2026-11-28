import R202

/-! R203: complete semantic three-fibre rigidity and exact fibre
parameterization for R50. No assertion about treewidth or CNF
encoding size is made here. -/

namespace RiemannR203

open RiemannR202

def zeroVec {I : Type} : I → Bool := fun _ => false

def xorVec {I : Type} (x t : I → Bool) : I → Bool :=
  fun i => toggle (x i) (t i)

theorem xorVec_zero {I : Type} (x : I → Bool) :
    xorVec x zeroVec = x := by
  funext i
  change toggle (x i) false = x i
  cases x i <;> rfl

theorem zero_xorVec {I : Type} (x : I → Bool) :
    xorVec zeroVec x = x := rfl

theorem xorVec_eq_self {I : Type} (x t : I → Bool)
    (h : xorVec x t = x) : t = zeroVec := by
  funext i
  change t i = false
  have hi : toggle (x i) (t i) = x i := congrFun h i
  cases hx : x i <;> cases ht : t i <;> simp_all [toggle]

theorem toggle_zero (a : Bool) : toggle a false = a := by
  cases a <;> rfl

structure Point (I : Type) where
  x : I → Bool
  a : Bool
  b : Bool
  z : I → Bool

inductive Tag where
  | zero
  | left
  | right
  deriving DecidableEq

def extend {I : Type} (x : I → Bool) : Tag → Point I
  | .zero => ⟨x, false, false, zeroVec⟩
  | .left => ⟨x, true, false, zeroVec⟩
  | .right => ⟨x, false, true, x⟩

def label {I : Type} (p : Point I) : Tag :=
  if p.b then .right else if p.a then .left else .zero

def model {I : Type} (G : (I → Bool) → Prop) (p : Point I) : Prop :=
  G p.x ∧ fiber zeroVec p.x p.a p.b p.z

def gateModel {I : Type} (G : (I → Bool) → Prop) (p : Point I) : Prop :=
  G p.x ∧ (p.a && p.b) = false ∧ p.z = (fun i => p.b && p.x i)

theorem gate_model_iff {I : Type} (G : (I → Bool) → Prop) (p : Point I) :
    gateModel G p ↔ model G p := by
  cases p with
  | mk x a b z =>
    cases a <;> cases b <;> simp [gateModel, model, fiber, zeroVec] <;> intro _ <;> rfl

theorem extend_x {I : Type} (x : I → Bool) (t : Tag) :
    (extend x t).x = x := by
  cases t <;> rfl

theorem label_extend {I : Type} (x : I → Bool) (t : Tag) :
    label (extend x t) = t := by
  cases t <;> rfl

theorem model_extend {I : Type} (G : (I → Bool) → Prop)
    (x : I → Bool) (t : Tag) (hx : G x) : model G (extend x t) := by
  cases t <;> simp [model, extend, fiber, hx]

theorem extend_label_of_model {I : Type} (G : (I → Bool) → Prop)
    (p : Point I) (hp : model G p) : extend p.x (label p) = p := by
  rcases p with ⟨x, a, b, z⟩
  change G x ∧ ((a = false ∧ b = false ∧ z = zeroVec) ∨
    (a = true ∧ b = false ∧ z = zeroVec) ∨
    (a = false ∧ b = true ∧ z = x)) at hp
  rcases hp.2 with ⟨ha,hb,hz⟩ | ⟨ha,hb,hz⟩ | ⟨ha,hb,hz⟩
  all_goals (subst a; subst b; subst z; rfl)

-- The fibre is bijectively parameterized by exactly three distinct tags.
theorem extend_injective {I : Type} (x y : I → Bool) (t u : Tag)
    (h : extend x t = extend y u) : x = y ∧ t = u := by
  constructor
  · have hh := congrArg (fun p : Point I => p.x) h
    simpa only [extend_x] using hh
  · have hh := congrArg (fun p : Point I => label p) h
    simpa only [label_extend] using hh

theorem satisfiable_iff {I : Type} (G : (I → Bool) → Prop) :
    (∃ p, model G p) ↔ ∃ x, G x := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p.x,hp.1⟩
  · rintro ⟨x,hx⟩
    exact ⟨extend x .zero, model_extend G x .zero hx⟩

def translate {I : Type} (p d : Point I) : Point I :=
  ⟨xorVec p.x d.x, toggle p.a d.a, toggle p.b d.b, xorVec p.z d.z⟩

def zeroMask {I : Type} (d : Point I) : Prop :=
  d.x = zeroVec ∧ d.a = false ∧ d.b = false ∧ d.z = zeroVec

def preserves {I : Type} (G : (I → Bool) → Prop) (d : Point I) : Prop :=
  ∀ p, model G p ↔ model G (translate p d)

theorem translate_of_zero_mask {I : Type} (p d : Point I)
    (hd : zeroMask d) : translate p d = p := by
  rcases hd with ⟨hx,ha,hb,hz⟩
  cases p
  simp [translate, hx, ha, hb, hz, xorVec_zero, toggle_zero]

-- Even the forward inclusion of a nonempty solution set forces zero shift.
theorem global_rigidity {I : Type} (G : (I → Bool) → Prop)
    (x : I → Bool) (d : Point I) (hx : G x)
    (h : ∀ p, model G p → model G (translate p d)) : zeroMask d := by
  have h00 := (h (extend x .zero) (model_extend G x .zero hx)).2
  have h10 := (h (extend x .left) (model_extend G x .left hx)).2
  have h01 := (h (extend x .right) (model_extend G x .right hx)).2
  change fiber zeroVec (xorVec x d.x) d.a d.b (xorVec zeroVec d.z) at h00
  change fiber zeroVec (xorVec x d.x) (!d.a) d.b (xorVec zeroVec d.z) at h10
  change fiber zeroVec (xorVec x d.x) d.a (!d.b) (xorVec x d.z) at h01
  rw [zero_xorVec] at h00 h10
  obtain ⟨ha,hb,hz,he⟩ :=
    three_fiber_rigidity zeroVec x (xorVec x d.x) d.z
      xorVec xorVec_zero d.a d.b h00 h10 h01
  exact ⟨xorVec_eq_self x d.x he.symm, ha,hb,hz⟩

-- The full stabilizer is either all masks (empty original solution set)
-- or just the zero mask (nonempty solution set).
theorem stabilizer_dichotomy {I : Type} (G : (I → Bool) → Prop) (d : Point I) :
    preserves G d ↔ (∀ x, ¬ G x) ∨ zeroMask d := by
  classical
  constructor
  · intro hp
    by_cases h : ∃ x, G x
    · obtain ⟨x,hx⟩ := h
      exact Or.inr (global_rigidity G x d hx (fun p h' => (hp p).mp h'))
    · exact Or.inl (fun x hx => h ⟨x,hx⟩)
  · intro h p
    rcases h with h | h
    · constructor <;> intro hp <;> exact False.elim (h _ hp.1)
    · rw [translate_of_zero_mask p d h]

end RiemannR203

#print axioms RiemannR203.xorVec_zero
#print axioms RiemannR203.zero_xorVec
#print axioms RiemannR203.xorVec_eq_self
#print axioms RiemannR203.toggle_zero
#print axioms RiemannR203.gate_model_iff
#print axioms RiemannR203.extend_x
#print axioms RiemannR203.label_extend
#print axioms RiemannR203.model_extend
#print axioms RiemannR203.extend_label_of_model
#print axioms RiemannR203.extend_injective
#print axioms RiemannR203.satisfiable_iff
#print axioms RiemannR203.translate_of_zero_mask
#print axioms RiemannR203.global_rigidity
#print axioms RiemannR203.stabilizer_dichotomy
