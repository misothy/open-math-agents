import R204
import R218

/-! R241: actual compact CNF, not only its abstract fibre model.
Each original coordinate must occur in the left or right selector. Repetition
is allowed (in particular the last coordinate of an odd-sized cube). -/
namespace RiemannR241
open RiemannR216 (Lit Clause Formula Refutes Survives binary ternary positive negative)
open RiemannR217Bridge (Sat encode)
open RiemannR217 (PC one)
open RiemannR218 (models sat_binary sat_ternary)
open RiemannR204 (Point Tag extend label model gateModel translate zeroMask)

inductive Var (I J : Type) where
  | original : I → Var I J
  | a : Var I J
  | b : Var I J
  | z : J → Var I J

inductive Extra {I J : Type} (L R : J → I) : Formula (Var I J) where
  | flags : Extra L R (binary (negative .a) (negative .b))
  | leftOn (j : J) : Extra L R (ternary (negative .a) (negative (.original (L j))) (positive (.z j)))
  | leftOff (j : J) : Extra L R (ternary (negative .a) (positive (.original (L j))) (negative (.z j)))
  | rightOn (j : J) : Extra L R (ternary (negative .b) (negative (.original (R j))) (positive (.z j)))
  | rightOff (j : J) : Extra L R (ternary (negative .b) (positive (.original (R j))) (negative (.z j)))
  | off (j : J) : Extra L R (ternary (positive .a) (positive .b) (negative (.z j)))

def rho {I J : Type} : Var I J → Option Bool
  | .original _ => none
  | _ => some false

def value {I J : Type} (p : Point I J) : Var I J → Bool
  | .original i => p.x i
  | .a => p.a
  | .b => p.b
  | .z j => p.z j

def left {I J : Type} (L : J → I) (x : I → Bool) : J → Bool := fun j => x (L j)

def expanded {I J : Type} (G : Formula (Var I J)) (L R : J → I) : Formula (Var I J) :=
  fun c => G c ∨ Extra L R c

def original {I J : Type} (G : Formula (Var I J)) (L R : J → I) (x : I → Bool) : Prop :=
  models G (value (extend (left L) (left R) x .zero))

theorem extra_retract {I J : Type} (L R : J → I) (c : Clause (Var I J))
    (h : Extra L R c) : ¬ Survives rho c := by
  intro hs
  cases h with
  | flags => exact hs (negative .a) (Or.inl rfl) rfl
  | leftOn j => exact hs (negative .a) (Or.inl rfl) rfl
  | leftOff j => exact hs (negative .a) (Or.inl rfl) rfl
  | rightOn j => exact hs (negative .b) (Or.inl rfl) rfl
  | rightOff j => exact hs (negative .b) (Or.inl rfl) rfl
  | off j => exact hs (negative (.z j)) (Or.inr (Or.inr rfl)) rfl

theorem local_iff (a b l r z : Bool) :
    ((a = false ∨ b = false) ∧
     (a = false ∨ l = false ∨ z = true) ∧
     (a = false ∨ l = true ∨ z = false) ∧
     (b = false ∨ r = false ∨ z = true) ∧
     (b = false ∨ r = true ∨ z = false) ∧
     (a = true ∨ b = true ∨ z = false)) ↔
    ((a && b) = false ∧ z = ((a && l) || (b && r))) := by
  cases a <;> cases b <;> cases l <;> cases r <;> cases z <;> decide

theorem actual_extra {I J : Type} (L R : J → I) (p : Point I J) :
    models (Extra L R) (value p) ↔
    (p.a && p.b) = false ∧ p.z = (fun j => (p.a && p.x (L j)) || (p.b && p.x (R j))) := by
  constructor
  · intro h
    have hf : p.a = false ∨ p.b = false :=
      (sat_binary (value p) _ _).mp (h _ Extra.flags)
    refine ⟨(RiemannR218.flags_iff _ _).mp hf,?_⟩
    funext j
    have h1 := (sat_ternary (value p) _ _ _).mp (h _ (Extra.leftOn j))
    have h2 := (sat_ternary (value p) _ _ _).mp (h _ (Extra.leftOff j))
    have h3 := (sat_ternary (value p) _ _ _).mp (h _ (Extra.rightOn j))
    have h4 := (sat_ternary (value p) _ _ _).mp (h _ (Extra.rightOff j))
    have h5 := (sat_ternary (value p) _ _ _).mp (h _ (Extra.off j))
    exact ((local_iff p.a p.b (p.x (L j)) (p.x (R j)) (p.z j)).mp
      ⟨hf,h1,h2,h3,h4,h5⟩).2
  · rintro ⟨hf,hz⟩ c hc
    have hl := fun j => (local_iff p.a p.b (p.x (L j)) (p.x (R j)) (p.z j)).mpr
      ⟨hf,congrFun hz j⟩
    cases hc with
    | flags => exact (sat_binary (value p) _ _).mpr ((RiemannR218.flags_iff _ _).mpr hf)
    | leftOn j => exact (sat_ternary (value p) _ _ _).mpr (hl j).2.1
    | leftOff j => exact (sat_ternary (value p) _ _ _).mpr (hl j).2.2.1
    | rightOn j => exact (sat_ternary (value p) _ _ _).mpr (hl j).2.2.2.1
    | rightOff j => exact (sat_ternary (value p) _ _ _).mpr (hl j).2.2.2.2.1
    | off j => exact (sat_ternary (value p) _ _ _).mpr (hl j).2.2.2.2.2

theorem original_free {I J : Type} (G : Formula (Var I J)) (L R : J → I)
    (hfree : ∀ c, G c → ∀ l, c l → rho l.1 = none) (p : Point I J) :
    models G (value p) ↔ original G L R p.x := by
  have he : ∀ c, G c → ∀ l, c l →
      value p l.1 = value (extend (left L) (left R) p.x .zero) l.1 := by
    intro c hc l hl
    have hh := hfree c hc l hl
    rcases l with ⟨v,b⟩
    cases v <;> simp [rho,value,extend] at hh ⊢
  constructor
  · intro h c hc
    obtain ⟨l,hl,hv⟩ := h c hc
    exact ⟨l,hl,(he c hc l hl).symm.trans hv⟩
  · intro h c hc
    obtain ⟨l,hl,hv⟩ := h c hc
    exact ⟨l,hl,(he c hc l hl).trans hv⟩

theorem actual_model {I J : Type} (G : Formula (Var I J)) (L R : J → I)
    (hfree : ∀ c, G c → ∀ l, c l → rho l.1 = none) (p : Point I J) :
    models (expanded G L R) (value p) ↔ model (original G L R) (left L) (left R) p := by
  rw [← RiemannR204.gate_model_iff]
  constructor
  · intro h
    exact ⟨(original_free G L R hfree p).mp (fun c hc => h c (Or.inl hc)),
      (actual_extra L R p).mp (fun c hc => h c (Or.inr hc))⟩
  · rintro ⟨hg,he⟩ c hc
    rcases hc with hc | hc
    · exact (original_free G L R hfree p).mpr hg c hc
    · exact (actual_extra L R p).mpr he c hc

theorem coverage_injective {I J : Type} (L R : J → I)
    (cover : ∀ i, (∃ j, L j = i) ∨ ∃ j, R j = i)
    (x y : I → Bool) (hl : left L x = left L y) (hr : left R x = left R y) : x = y := by
  funext i
  rcases cover i with ⟨j,hj⟩ | ⟨j,hj⟩
  · subst i; exact congrFun hl j
  · subst i; exact congrFun hr j

/-- The actual compact CNF has exactly the three tagged extensions,
trivial translation stabilizer for nonempty models, and unchanged
joint resolution budgets and Boolean-ring PC degree budgets. -/
theorem compact_rigidity_and_proof_budgets {I J : Type}
    (G : Formula (Var I J)) (L R : J → I)
    (cover : ∀ i, (∃ j, L j = i) ∨ ∃ j, R j = i)
    (hfree : ∀ c, G c → ∀ l, c l → rho l.1 = none) :
    (∀ p, models (expanded G L R) (value p) ↔
      original G L R p.x ∧ extend (left L) (left R) p.x (label p) = p) ∧
    (∀ d : Point I J, (∀ p, models (expanded G L R) (value p) ↔
      models (expanded G L R) (value (translate p d))) ↔
      (∀ x, ¬ original G L R x) ∨ zeroMask d) ∧
    (∀ w n d : Nat,
      (Refutes (expanded G L R) w n ↔ Refutes G w n) ∧
      (PC (encode (expanded G L R)) d one ↔ PC (encode G) d one)) := by
  refine ⟨?_,?_,?_⟩
  · intro p
    rw [actual_model G L R hfree]
    constructor
    · intro hp
      exact ⟨hp.1,RiemannR204.extend_label_of_model _ _ _ p hp⟩
    · rintro ⟨hx,he⟩
      rw [← he]
      exact RiemannR204.model_extend _ _ _ p.x (label p) hx
  · intro d
    have he : (∀ p, models (expanded G L R) (value p) ↔
      models (expanded G L R) (value (translate p d))) ↔
      RiemannR204.preserves (original G L R) (left L) (left R) d := by
      unfold RiemannR204.preserves
      simp only [actual_model G L R hfree]
    exact he.trans (RiemannR204.stabilizer_dichotomy _ _ _ (coverage_injective L R cover) d)
  · intro w n d
    exact ⟨RiemannR216.misothy_retractable_resolution_iff rho G (Extra L R) w n hfree (extra_retract L R),
      RiemannR217Bridge.misothy_cnf_pc_iff rho G (Extra L R) d hfree (extra_retract L R)⟩

end RiemannR241

#print axioms RiemannR241.extra_retract
#print axioms RiemannR241.local_iff
#print axioms RiemannR241.actual_extra
#print axioms RiemannR241.original_free
#print axioms RiemannR241.actual_model
#print axioms RiemannR241.coverage_injective
#print axioms RiemannR241.compact_rigidity_and_proof_budgets
