import R216
import R217

/-! R217 bridge: the actual R216 CNF is mapped to Boolean-ring clause
falsity polynomials. This connects the same original clause family to
both resolution and Polynomial Calculus. -/
namespace RiemannR217Bridge
open RiemannR216 (Lit Clause R50Var R50Extra zeroAux Survives)
open RiemannR217 (Val Poly zero one setVal restrict PC)

def Sat {V : Type} (c : Clause V) (x : Val V) : Prop :=
  ∃ l, c l ∧ x l.1 = l.2

noncomputable def clausePoly {V : Type} (c : Clause V) : Poly V := by
  classical
  exact fun x => if Sat c x then false else true

def encode {V : Type} (F : RiemannR216.Formula V) :
    RiemannR217.Formula V :=
  fun p => ∃ c, F c ∧ p = clausePoly c

theorem clausePoly_free {V : Type} (rho : V → Option Bool)
    (c : Clause V) (h : ∀ l, c l → rho l.1 = none) :
    restrict rho (clausePoly c) = clausePoly c := by
  classical
  funext x
  have he : Sat c (setVal rho x) ↔ Sat c x := by
    constructor
    · rintro ⟨l,hl,hv⟩
      exact ⟨l,hl,by simpa [setVal,h l hl] using hv⟩
    · rintro ⟨l,hl,hv⟩
      exact ⟨l,hl,by simpa [setVal,h l hl] using hv⟩
  change (if Sat c (setVal rho x) then false else true) =
    (if Sat c x then false else true)
  rw [he]

theorem clausePoly_satisfied {V : Type} (rho : V → Option Bool)
    (c : Clause V) (h : ¬ Survives rho c) :
    restrict rho (clausePoly c) = zero := by
  classical
  funext x
  have hs : Sat c (setVal rho x) := by
    by_cases hn : Sat c (setVal rho x)
    · exact hn
    · exact False.elim (h (fun l hl he => hn ⟨l,hl,by simp [setVal,he]⟩))
  change (if Sat c (setVal rho x) then false else true) = false
  rw [if_pos hs]

theorem encode_union {V : Type} (G H : RiemannR216.Formula V) :
    encode (fun c => G c ∨ H c) = (fun p => encode G p ∨ encode H p) := by
  funext p
  apply propext
  constructor
  · rintro ⟨c,hc,he⟩
    rcases hc with h | h
    · exact Or.inl ⟨c,h,he⟩
    · exact Or.inr ⟨c,h,he⟩
  · rintro (⟨c,hc,he⟩ | ⟨c,hc,he⟩)
    · exact ⟨c,Or.inl hc,he⟩
    · exact ⟨c,Or.inr hc,he⟩

/-- PC degree equivalence for precisely the same clause predicates as
the R216 resolution theorem. -/
theorem misothy_cnf_pc_iff {V : Type} (rho : V → Option Bool)
    (G H : RiemannR216.Formula V) (d : Nat)
    (hfree : ∀ c, G c → ∀ l, c l → rho l.1 = none)
    (hsat : ∀ c, H c → ¬ Survives rho c) :
    PC (encode (fun c => G c ∨ H c)) d one ↔ PC (encode G) d one := by
  rw [encode_union]
  apply RiemannR217.misothy_retractable_pc_iff rho (encode G) (encode H) d
  · rintro p ⟨c,hc,rfl⟩
    exact clausePoly_free rho c (hfree c hc)
  · rintro p ⟨c,hc,rfl⟩
    exact clausePoly_satisfied rho c (hsat c hc)

/-- Concrete original R50/R51 simultaneous proof-budget preservation.
No assertion about a different, non-quotiented PC model. -/
theorem misothy_r50_joint_proof_budgets {I : Type}
    (G : RiemannR216.Formula (R50Var I)) (w n d : Nat)
    (hfree : ∀ c, G c → ∀ l, c l → zeroAux l.1 = none) :
    (RiemannR216.Refutes (fun c => G c ∨ R50Extra I c) w n ↔
      RiemannR216.Refutes G w n) ∧
    (PC (encode (fun c => G c ∨ R50Extra I c)) d one ↔
      PC (encode G) d one) := by
  exact ⟨RiemannR216.misothy_r50_resolution_iff G w n hfree,
    misothy_cnf_pc_iff zeroAux G (R50Extra I) d hfree
      RiemannR216.r50_extra_satisfied⟩

end RiemannR217Bridge

#print axioms RiemannR217Bridge.clausePoly_free
#print axioms RiemannR217Bridge.clausePoly_satisfied
#print axioms RiemannR217Bridge.encode_union
#print axioms RiemannR217Bridge.misothy_cnf_pc_iff
#print axioms RiemannR217Bridge.misothy_r50_joint_proof_budgets
