import Std

/-! R217: Boolean-ring Polynomial Calculus over F2.
Polynomials are functions on Boolean valuations with a bounded
sum-of-monomials representation. Zero is available for free.
The degree bound is existential representation degree, not the degree
of a particular unevaluated expression. -/
namespace RiemannR217

abbrev Val (V : Type) := V → Bool
abbrev Poly (V : Type) := Val V → Bool
abbrev Formula (V : Type) := Poly V → Prop

def zero {V : Type} : Poly V := fun _ => false
def one {V : Type} : Poly V := fun _ => true
def add {V : Type} (p q : Poly V) : Poly V :=
  fun x => Bool.xor (p x) (q x)
def mulVar {V : Type} (v : V) (p : Poly V) : Poly V :=
  fun x => x v && p x
def monomial {V : Type} : List V → Poly V
  | [] => one
  | v :: vs => mulVar v (monomial vs)

inductive Degree {V : Type} (d : Nat) : Poly V → Prop where
  | zero : Degree d zero
  | monomial (vs : List V) : vs.length ≤ d → Degree d (monomial vs)
  | add {p q : Poly V} : Degree d p → Degree d q → Degree d (add p q)

def setVal {V : Type} (rho : V → Option Bool) (x : Val V) : Val V :=
  fun v => (rho v).getD (x v)
def restrict {V : Type} (rho : V → Option Bool) (p : Poly V) : Poly V :=
  fun x => p (setVal rho x)

theorem restrict_zero {V : Type} (rho : V → Option Bool) :
    restrict rho zero = zero := rfl
theorem restrict_one {V : Type} (rho : V → Option Bool) :
    restrict rho one = one := rfl
theorem restrict_add {V : Type} (rho : V → Option Bool) (p q : Poly V) :
    restrict rho (add p q) = add (restrict rho p) (restrict rho q) := rfl

theorem restrict_mul_false {V : Type} (rho : V → Option Bool) (v : V) (p : Poly V)
    (h : rho v = some false) : restrict rho (mulVar v p) = zero := by
  funext x
  simp [restrict,mulVar,setVal,h,zero]

theorem restrict_mul_true {V : Type} (rho : V → Option Bool) (v : V) (p : Poly V)
    (h : rho v = some true) : restrict rho (mulVar v p) = restrict rho p := by
  funext x
  simp [restrict,mulVar,setVal,h]

theorem restrict_mul_free {V : Type} (rho : V → Option Bool) (v : V) (p : Poly V)
    (h : rho v = none) :
    restrict rho (mulVar v p) = mulVar v (restrict rho p) := by
  funext x
  simp [restrict,mulVar,setVal,h]

theorem mul_zero {V : Type} (v : V) : mulVar v zero = zero := by
  funext x
  simp [mulVar,zero]

theorem monomial_restrict {V : Type} (rho : V → Option Bool) (vs : List V) :
    restrict rho (monomial vs) = zero ∨
    ∃ ws : List V, ws.length ≤ vs.length ∧
      restrict rho (monomial vs) = monomial ws := by
  induction vs with
  | nil => exact Or.inr ⟨[],by simp,rfl⟩
  | cons v vs ih =>
    change restrict rho (mulVar v (monomial vs)) = zero ∨
      ∃ ws : List V, ws.length ≤ (v :: vs).length ∧
        restrict rho (mulVar v (monomial vs)) = monomial ws
    cases hv : rho v with
    | none =>
      rw [restrict_mul_free rho v _ hv]
      rcases ih with hz | ⟨ws,hw,he⟩
      · rw [hz,mul_zero]
        exact Or.inl rfl
      · right
        refine ⟨v :: ws,by simpa using Nat.succ_le_succ hw,?_⟩
        rw [he]
        rfl
    | some b =>
      cases b
      · exact Or.inl (restrict_mul_false rho v _ hv)
      · rw [restrict_mul_true rho v _ hv]
        rcases ih with hz | ⟨ws,hw,he⟩
        · exact Or.inl hz
        · exact Or.inr ⟨ws,by simp; omega,he⟩

/-- Substitution cannot increase Boolean-ring representation degree. -/
theorem degree_restrict {V : Type} (rho : V → Option Bool) (d : Nat)
    (p : Poly V) (hp : Degree d p) : Degree d (restrict rho p) := by
  induction hp with
  | zero => exact Degree.zero
  | monomial vs hv =>
    rcases monomial_restrict rho vs with h | ⟨ws,hw,he⟩
    · rw [h]; exact Degree.zero
    · rw [he]; exact Degree.monomial ws (Nat.le_trans hw hv)
  | add hp hq ihp ihq =>
    exact Degree.add ihp ihq

inductive PC {V : Type} (F : Formula V) (d : Nat) : Poly V → Prop where
  | zero : PC F d zero
  | initial {p : Poly V} : F p → Degree d p → PC F d p
  | add {p q : Poly V} : PC F d p → PC F d q → PC F d (add p q)
  | mul {p : Poly V} (v : V) :
      PC F d p → Degree d (mulVar v p) → PC F d (mulVar v p)

theorem pc_degree {V : Type} {F : Formula V} {d : Nat} {p : Poly V}
    (h : PC F d p) : Degree d p := by
  induction h with
  | zero => exact Degree.zero
  | initial _ hd => exact hd
  | add _ _ hp hq => exact Degree.add hp hq
  | mul _ _ hd _ => exact hd

theorem pc_mono {V : Type} {F G : Formula V} {d : Nat}
    (hFG : ∀ p, F p → G p) {p : Poly V} (h : PC F d p) : PC G d p := by
  induction h with
  | zero => exact PC.zero
  | initial hp hd => exact PC.initial (hFG _ hp) hd
  | add _ _ hp hq => exact PC.add hp hq
  | mul v _ hd ih => exact PC.mul v ih hd

/-- Every degree-bounded derivation projects to a derivation of the
same degree bound; projected axioms must be zero or target axioms. -/
theorem pc_restrict {V : Type} (rho : V → Option Bool) (F G : Formula V)
    (d : Nat) (hax : ∀ p, F p → restrict rho p = zero ∨ G (restrict rho p))
    (p : Poly V) (h : PC F d p) : PC G d (restrict rho p) := by
  induction h with
  | zero => exact PC.zero
  | initial hp hd =>
    rcases hax _ hp with hz | hg
    · rw [hz]; exact PC.zero
    · exact PC.initial hg (degree_restrict rho d _ hd)
  | add _ _ hp hq => exact PC.add hp hq
  | @mul p v hp hd ih =>
    cases hv : rho v with
    | none =>
      have hb := degree_restrict rho d _ hd
      rw [restrict_mul_free rho v p hv] at hb ⊢
      exact PC.mul v ih hb
    | some b =>
      cases b
      · rw [restrict_mul_false rho v p hv]; exact PC.zero
      · rw [restrict_mul_true rho v p hv]; exact ih

/-- Original R51.B, for Boolean-ring PC over F2: exact feasibility
of every degree bound under a uniform retractable extension. -/
theorem misothy_retractable_pc_iff {V : Type} (rho : V → Option Bool)
    (G H : Formula V) (d : Nat)
    (hfree : ∀ p, G p → restrict rho p = p)
    (hzero : ∀ p, H p → restrict rho p = zero) :
    PC (fun p => G p ∨ H p) d one ↔ PC G d one := by
  constructor
  · intro h
    apply pc_restrict rho _ G d ?_ one h
    intro p hp
    rcases hp with hp | hp
    · right; rw [hfree p hp]; exact hp
    · exact Or.inl (hzero p hp)
  · exact pc_mono (fun _ hp => Or.inl hp)

end RiemannR217

#print axioms RiemannR217.monomial_restrict
#print axioms RiemannR217.degree_restrict
#print axioms RiemannR217.pc_degree
#print axioms RiemannR217.pc_restrict
#print axioms RiemannR217.misothy_retractable_pc_iff
