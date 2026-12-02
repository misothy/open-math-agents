import R202

/-! R204: compact three-fibre rigidification. The exact counting of
translation orbits and the optimal auxiliary dimension are separate
mathematical arguments in the research note, not claimed by this file. -/
namespace RiemannR204
open RiemannR202

def localClauses (a b l r z : Bool) : Bool :=
  !(a && b) && (!a || !l || z) && (!a || l || !z) &&
  (!b || !r || z) && (!b || r || !z) && (a || b || !z)

theorem local_clauses_correct (a b l r z : Bool) :
    localClauses a b l r z =
      (!(a && b) && (z == ((a && l) || (b && r)))) := by
  cases a <;> cases b <;> cases l <;> cases r <;> cases z <;> rfl

def splitFiber {A : Type} (o l r : A) (a b : Bool) (z : A) : Prop :=
  (a = false ∧ b = false ∧ z = o) ∨
  (a = true ∧ b = false ∧ z = l) ∨
  (a = false ∧ b = true ∧ z = r)

theorem split_fiber_rigidity {A : Type} (o l r l' r' t : A)
    (shift : A → A → A) (hz : ∀ v, shift v o = v) (a b : Bool)
    (h00 : splitFiber o l' r' a b t)
    (h10 : splitFiber o l' r' (!a) b (shift l t))
    (h01 : splitFiber o l' r' a (!b) (shift r t)) :
    a = false ∧ b = false ∧ t = o ∧ l = l' ∧ r = r' := by
  cases a <;> cases b
  · have ht : t = o := by simpa [splitFiber] using h00
    have hl : shift l t = l' := by simpa [splitFiber] using h10
    have hr : shift r t = r' := by simpa [splitFiber] using h01
    exact ⟨rfl,rfl,ht,by simpa [ht,hz] using hl,by simpa [ht,hz] using hr⟩
  · simp [splitFiber] at h10
  · simp [splitFiber] at h01
  · simp [splitFiber] at h00

def zeroVec {I : Type} : I → Bool := fun _ => false
def xorVec {I : Type} (x t : I → Bool) : I → Bool :=
  fun i => toggle (x i) (t i)

theorem xorVec_zero {I : Type} (x : I → Bool) :
    xorVec x zeroVec = x := by
  funext i
  change toggle (x i) false = x i
  cases x i <;> rfl

theorem zero_xorVec {I : Type} (x : I → Bool) : xorVec zeroVec x = x := rfl

theorem xorVec_eq_self {I : Type} (x t : I → Bool)
    (h : xorVec x t = x) : t = zeroVec := by
  funext i
  change t i = false
  have hi : toggle (x i) (t i) = x i := congrFun h i
  cases hx : x i <;> cases ht : t i <;> simp_all [toggle]

theorem toggle_zero (a : Bool) : toggle a false = a := by
  cases a <;> rfl

structure Point (I J : Type) where
  x : I → Bool
  a : Bool
  b : Bool
  z : J → Bool

inductive Tag where
  | zero
  | left
  | right
  deriving DecidableEq

def extend {I J : Type} (L R : (I → Bool) → J → Bool)
    (x : I → Bool) : Tag → Point I J
  | .zero => ⟨x,false,false,zeroVec⟩
  | .left => ⟨x,true,false,L x⟩
  | .right => ⟨x,false,true,R x⟩

def label {I J : Type} (p : Point I J) : Tag :=
  if p.b then .right else if p.a then .left else .zero

def model {I J : Type} (G : (I → Bool) → Prop)
    (L R : (I → Bool) → J → Bool) (p : Point I J) : Prop :=
  G p.x ∧ splitFiber zeroVec (L p.x) (R p.x) p.a p.b p.z

def gateModel {I J : Type} (G : (I → Bool) → Prop)
    (L R : (I → Bool) → J → Bool) (p : Point I J) : Prop :=
  G p.x ∧ (p.a && p.b) = false ∧
  p.z = (fun i => (p.a && L p.x i) || (p.b && R p.x i))

theorem gate_model_iff {I J : Type} (G : (I → Bool) → Prop)
    (L R : (I → Bool) → J → Bool) (p : Point I J) :
    gateModel G L R p ↔ model G L R p := by
  cases p with
  | mk x a b z =>
    cases a <;> cases b <;> simp [gateModel, model, splitFiber, zeroVec] <;> intro _ <;> rfl

theorem extend_x {I J : Type} (L R : (I → Bool) → J → Bool)
    (x : I → Bool) (t : Tag) : (extend L R x t).x = x := by
  cases t <;> rfl

theorem label_extend {I J : Type} (L R : (I → Bool) → J → Bool)
    (x : I → Bool) (t : Tag) : label (extend L R x t) = t := by
  cases t <;> rfl

theorem model_extend {I J : Type} (G : (I → Bool) → Prop)
    (L R : (I → Bool) → J → Bool) (x : I → Bool) (t : Tag) (hx : G x) :
    model G L R (extend L R x t) := by
  cases t <;> simp [model, extend, splitFiber, hx]

theorem extend_label_of_model {I J : Type} (G : (I → Bool) → Prop)
    (L R : (I → Bool) → J → Bool) (p : Point I J)
    (hp : model G L R p) : extend L R p.x (label p) = p := by
  rcases p with ⟨x,a,b,z⟩
  change G x ∧ ((a = false ∧ b = false ∧ z = zeroVec) ∨
    (a = true ∧ b = false ∧ z = L x) ∨
    (a = false ∧ b = true ∧ z = R x)) at hp
  rcases hp.2 with ⟨ha,hb,hz⟩ | ⟨ha,hb,hz⟩ | ⟨ha,hb,hz⟩
  all_goals (subst a; subst b; subst z; rfl)

theorem extend_injective {I J : Type} (L R : (I → Bool) → J → Bool)
    (x y : I → Bool) (t u : Tag) (h : extend L R x t = extend L R y u) :
    x = y ∧ t = u := by
  constructor
  · have hh := congrArg (fun p : Point I J => p.x) h
    simpa only [extend_x] using hh
  · have hh := congrArg (fun p : Point I J => label p) h
    simpa only [label_extend] using hh

theorem satisfiable_iff {I J : Type} (G : (I → Bool) → Prop)
    (L R : (I → Bool) → J → Bool) :
    (∃ p, model G L R p) ↔ ∃ x, G x := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨p.x,hp.1⟩
  · rintro ⟨x,hx⟩
    exact ⟨extend L R x .zero, model_extend G L R x .zero hx⟩

def translate {I J : Type} (p d : Point I J) : Point I J :=
  ⟨xorVec p.x d.x, toggle p.a d.a, toggle p.b d.b, xorVec p.z d.z⟩

def zeroMask {I J : Type} (d : Point I J) : Prop :=
  d.x = zeroVec ∧ d.a = false ∧ d.b = false ∧ d.z = zeroVec

def preserves {I J : Type} (G : (I → Bool) → Prop)
    (L R : (I → Bool) → J → Bool) (d : Point I J) : Prop :=
  ∀ p, model G L R p ↔ model G L R (translate p d)

theorem translate_of_zero_mask {I J : Type} (p d : Point I J)
    (hd : zeroMask d) : translate p d = p := by
  rcases hd with ⟨hx,ha,hb,hz⟩
  cases p
  simp [translate,hx,ha,hb,hz,xorVec_zero,toggle_zero]

theorem global_rigidity {I J : Type} (G : (I → Bool) → Prop)
    (L R : (I → Bool) → J → Bool)
    (hinj : ∀ x y, L x = L y → R x = R y → x = y)
    (x : I → Bool) (d : Point I J) (hx : G x)
    (h : ∀ p, model G L R p → model G L R (translate p d)) : zeroMask d := by
  have h00 := (h (extend L R x .zero) (model_extend G L R x .zero hx)).2
  have h10 := (h (extend L R x .left) (model_extend G L R x .left hx)).2
  have h01 := (h (extend L R x .right) (model_extend G L R x .right hx)).2
  change splitFiber zeroVec (L (xorVec x d.x)) (R (xorVec x d.x)) d.a d.b
    (xorVec zeroVec d.z) at h00
  change splitFiber zeroVec (L (xorVec x d.x)) (R (xorVec x d.x)) (!d.a) d.b
    (xorVec (L x) d.z) at h10
  change splitFiber zeroVec (L (xorVec x d.x)) (R (xorVec x d.x)) d.a (!d.b)
    (xorVec (R x) d.z) at h01
  rw [zero_xorVec] at h00
  obtain ⟨ha,hb,hz,hl,hr⟩ :=
    split_fiber_rigidity zeroVec (L x) (R x) (L (xorVec x d.x)) (R (xorVec x d.x))
      d.z xorVec xorVec_zero d.a d.b h00 h10 h01
  exact ⟨xorVec_eq_self x d.x (hinj x (xorVec x d.x) hl hr).symm,ha,hb,hz⟩

theorem stabilizer_dichotomy {I J : Type} (G : (I → Bool) → Prop)
    (L R : (I → Bool) → J → Bool)
    (hinj : ∀ x y, L x = L y → R x = R y → x = y)
    (d : Point I J) :
    preserves G L R d ↔ (∀ x, ¬ G x) ∨ zeroMask d := by
  classical
  constructor
  · intro hp
    by_cases h : ∃ x, G x
    · obtain ⟨x,hx⟩ := h
      exact Or.inr (global_rigidity G L R hinj x d hx (fun p h' => (hp p).mp h'))
    · exact Or.inl (fun x hx => h ⟨x,hx⟩)
  · intro h p
    rcases h with h | h
    · constructor <;> intro hp <;> exact False.elim (h _ hp.1)
    · rw [translate_of_zero_mask p d h]

-- Exact split of an assignment on two index types, including padding by
-- restriction along any injective joint encoding.
theorem sum_split_injective {I J : Type} (x y : Sum I J → Bool)
    (hl : (fun i => x (Sum.inl i)) = (fun i => y (Sum.inl i)))
    (hr : (fun j => x (Sum.inr j)) = (fun j => y (Sum.inr j))) : x = y := by
  funext i
  cases i with
  | inl a => exact congrFun hl a
  | inr b => exact congrFun hr b

end RiemannR204

#print axioms RiemannR204.local_clauses_correct
#print axioms RiemannR204.split_fiber_rigidity
#print axioms RiemannR204.xorVec_zero
#print axioms RiemannR204.zero_xorVec
#print axioms RiemannR204.xorVec_eq_self
#print axioms RiemannR204.toggle_zero
#print axioms RiemannR204.gate_model_iff
#print axioms RiemannR204.extend_x
#print axioms RiemannR204.label_extend
#print axioms RiemannR204.model_extend
#print axioms RiemannR204.extend_label_of_model
#print axioms RiemannR204.extend_injective
#print axioms RiemannR204.satisfiable_iff
#print axioms RiemannR204.translate_of_zero_mask
#print axioms RiemannR204.global_rigidity
#print axioms RiemannR204.stabilizer_dichotomy
#print axioms RiemannR204.sum_split_injective
