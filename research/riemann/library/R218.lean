import R203
import R216
import R217Bridge

/-! R218: single CNF semantics for the original R50 transform.
The finite enumeration theorem counts lists without duplicates, given
an exhaustive duplicate-free enumeration of original solutions. -/
namespace RiemannR218
open RiemannR216 (R50Var R50Extra Clause Lit Formula zeroAux binary ternary positive negative Refutes)
open RiemannR203 (Point Tag extend label model gateModel translate zeroMask zeroVec)
open RiemannR217Bridge (Sat encode)
open RiemannR217 (PC one)

def valuation {I : Type} (p : Point I) : R50Var I → Bool
  | .original i => p.x i
  | .a => p.a
  | .b => p.b
  | .z i => p.z i

def point {I : Type} (v : R50Var I → Bool) : Point I :=
  ⟨fun i => v (.original i), v .a, v .b, fun i => v (.z i)⟩

theorem point_valuation {I : Type} (p : Point I) :
    point (valuation p) = p := by
  cases p
  rfl

theorem valuation_point {I : Type} (v : R50Var I → Bool) :
    valuation (point v) = v := by
  funext i
  cases i <;> rfl

def models {V : Type} (F : Formula V) (x : V → Bool) : Prop :=
  ∀ c, F c → Sat c x

def expanded {I : Type} (G : Formula (R50Var I)) : Formula (R50Var I) :=
  fun c => G c ∨ R50Extra I c

def original {I : Type} (G : Formula (R50Var I)) (x : I → Bool) : Prop :=
  models G (valuation (extend x .zero))

theorem sat_binary {V : Type} (v : V → Bool) (a b : Lit V) :
    Sat (binary a b) v ↔ v a.1 = a.2 ∨ v b.1 = b.2 := by
  constructor
  · rintro ⟨l,hl,hv⟩
    rcases hl with h | h
    · subst l; exact Or.inl hv
    · subst l; exact Or.inr hv
  · rintro (h | h)
    · exact ⟨a,Or.inl rfl,h⟩
    · exact ⟨b,Or.inr rfl,h⟩

theorem sat_ternary {V : Type} (v : V → Bool) (a b c : Lit V) :
    Sat (ternary a b c) v ↔ v a.1 = a.2 ∨ v b.1 = b.2 ∨ v c.1 = c.2 := by
  constructor
  · rintro ⟨l,hl,hv⟩
    rcases hl with h | h | h
    · subst l; exact Or.inl hv
    · subst l; exact Or.inr (Or.inl hv)
    · subst l; exact Or.inr (Or.inr hv)
  · rintro (h | h | h)
    · exact ⟨a,Or.inl rfl,h⟩
    · exact ⟨b,Or.inr (Or.inl rfl),h⟩
    · exact ⟨c,Or.inr (Or.inr rfl),h⟩

theorem flags_iff (a b : Bool) :
    (a = false ∨ b = false) ↔ (a && b) = false := by
  cases a <;> cases b <;> decide

theorem gate_iff (x b z : Bool) :
    ((z = false ∨ b = true) ∧ (z = false ∨ x = true) ∧
      (z = true ∨ b = false ∨ x = false)) ↔ z = (b && x) := by
  cases x <;> cases b <;> cases z <;> decide

theorem extra_models_iff {I : Type} (p : Point I) :
    models (R50Extra I) (valuation p) ↔
      (p.a && p.b) = false ∧ p.z = (fun i => p.b && p.x i) := by
  constructor
  · intro h
    have hf := (sat_binary (valuation p) _ _).mp (h _ R50Extra.flags)
    refine ⟨(flags_iff p.a p.b).mp hf,?_⟩
    funext i
    have h1 := (sat_binary (valuation p) _ _).mp (h _ (R50Extra.gateLeft i))
    have h2 := (sat_binary (valuation p) _ _).mp (h _ (R50Extra.gateRight i))
    have h3 := (sat_ternary (valuation p) _ _ _).mp (h _ (R50Extra.gateForward i))
    exact (gate_iff (p.x i) p.b (p.z i)).mp ⟨h1,h2,h3⟩
  · rintro ⟨hf,hz⟩ c hc
    cases hc with
    | flags =>
      apply (sat_binary (valuation p) _ _).mpr
      exact (flags_iff p.a p.b).mpr hf
    | gateLeft i =>
      apply (sat_binary (valuation p) _ _).mpr
      exact ((gate_iff (p.x i) p.b (p.z i)).mpr (congrFun hz i)).1
    | gateRight i =>
      apply (sat_binary (valuation p) _ _).mpr
      exact ((gate_iff (p.x i) p.b (p.z i)).mpr (congrFun hz i)).2.1
    | gateForward i =>
      apply (sat_ternary (valuation p) _ _ _).mpr
      exact ((gate_iff (p.x i) p.b (p.z i)).mpr (congrFun hz i)).2.2

theorem original_models_iff {I : Type} (G : Formula (R50Var I))
    (hfree : ∀ c, G c → ∀ l, c l → zeroAux l.1 = none)
    (p : Point I) :
    models G (valuation p) ↔ original G p.x := by
  have he : ∀ c, G c → ∀ l, c l →
      valuation p l.1 = valuation (extend p.x .zero) l.1 := by
    intro c hc l hl
    have hf := hfree c hc l hl
    rcases l with ⟨v,b⟩
    cases v <;> simp [zeroAux,valuation,extend] at hf ⊢
  constructor
  · intro h c hc
    obtain ⟨l,hl,hv⟩ := h c hc
    exact ⟨l,hl,(he c hc l hl).symm.trans hv⟩
  · intro h c hc
    obtain ⟨l,hl,hv⟩ := h c hc
    exact ⟨l,hl,(he c hc l hl).trans hv⟩

/-- The actual clauses and the R203 three-fibre model are equivalent. -/
theorem cnf_model_iff {I : Type} (G : Formula (R50Var I))
    (hfree : ∀ c, G c → ∀ l, c l → zeroAux l.1 = none)
    (p : Point I) :
    models (expanded G) (valuation p) ↔ model (original G) p := by
  rw [← RiemannR203.gate_model_iff]
  constructor
  · intro h
    exact ⟨(original_models_iff G hfree p).mp (fun c hc => h c (Or.inl hc)),
      (extra_models_iff p).mp (fun c hc => h c (Or.inr hc))⟩
  · rintro ⟨hg,he⟩ c hc
    rcases hc with hc | hc
    · exact (original_models_iff G hfree p).mpr hg c hc
    · exact (extra_models_iff p).mpr he c hc

def extensions {I : Type} : List (I → Bool) → List (Point I)
  | [] => []
  | x :: xs => extend x .zero :: extend x .left :: extend x .right :: extensions xs

theorem extensions_length {I : Type} (xs : List (I → Bool)) :
    (extensions xs).length = 3 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [extensions,ih]; omega

theorem extensions_mem {I : Type} (xs : List (I → Bool)) (p : Point I) :
    p ∈ extensions xs ↔ ∃ x ∈ xs, ∃ t : Tag, p = extend x t := by
  induction xs with
  | nil => simp [extensions]
  | cons x xs ih =>
    simp only [extensions,List.mem_cons,ih]
    constructor
    · rintro (h | h | h | ⟨y,hy,t,ht⟩)
      · exact ⟨x,Or.inl rfl,.zero,h⟩
      · exact ⟨x,Or.inl rfl,.left,h⟩
      · exact ⟨x,Or.inl rfl,.right,h⟩
      · exact ⟨y,Or.inr hy,t,ht⟩
    · rintro ⟨y,hy,t,ht⟩
      rcases hy with he | he
      · subst y
        cases t
        · exact Or.inl ht
        · exact Or.inr (Or.inl ht)
        · exact Or.inr (Or.inr (Or.inl ht))
      · exact Or.inr (Or.inr (Or.inr ⟨y,he,t,ht⟩))

theorem extensions_nodup {I : Type} (xs : List (I → Bool))
    (hn : xs.Nodup) : (extensions xs).Nodup := by
  induction xs with
  | nil => simp [extensions]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hn
    have htail := ih ht
    have hnone : ∀ t : Tag, extend x t ∉ extensions xs := by
      intro t hm
      obtain ⟨y,hy,u,he⟩ := (extensions_mem xs _).mp hm
      have hxy := (RiemannR203.extend_injective x y t u he).1
      exact hx (hxy ▸ hy)
    have hne : ∀ t u : Tag, t ≠ u → extend x t ≠ extend x u := by
      intro t u h he
      exact h (RiemannR203.extend_injective x x t u he).2
    simp [extensions,List.nodup_cons,htail,hnone,
      hne .zero .left (by decide),hne .zero .right (by decide),
      hne .left .right (by decide)]

theorem cnf_enumeration {I : Type} (G : Formula (R50Var I))
    (hfree : ∀ c, G c → ∀ l, c l → zeroAux l.1 = none)
    (xs : List (I → Bool)) (hn : xs.Nodup)
    (hex : ∀ x, x ∈ xs ↔ original G x) :
    (extensions xs).Nodup ∧ (extensions xs).length = 3 * xs.length ∧
    ∀ p, p ∈ extensions xs ↔ models (expanded G) (valuation p) := by
  refine ⟨extensions_nodup xs hn,extensions_length xs,?_⟩
  intro p
  rw [cnf_model_iff G hfree p,extensions_mem]
  constructor
  · rintro ⟨x,hx,t,rfl⟩
    exact RiemannR203.model_extend _ x t ((hex x).mp hx)
  · intro hp
    exact ⟨p.x,(hex p.x).mpr hp.1,label p,
      (RiemannR203.extend_label_of_model _ p hp).symm⟩

/-- Original R50–51 in one theorem: exact parameterization, translation
stabilizer dichotomy, and both proof-budget regions of the same CNF. -/
theorem misothy_rigidity_theorem {I : Type} (G : Formula (R50Var I))
    (hfree : ∀ c, G c → ∀ l, c l → zeroAux l.1 = none) :
    ((∃ v, models (expanded G) v) ↔ ∃ x, original G x) ∧
    (∀ p, models (expanded G) (valuation p) ↔
       original G p.x ∧ extend p.x (label p) = p) ∧
    (∀ d : Point I, (∀ p, models (expanded G) (valuation p) ↔
       models (expanded G) (valuation (translate p d))) ↔
       (∀ x, ¬ original G x) ∨ zeroMask d) ∧
    (∀ w n d : Nat,
      (Refutes (expanded G) w n ↔ Refutes G w n) ∧
      (PC (encode (expanded G)) d one ↔ PC (encode G) d one)) := by
  refine ⟨?_,?_,?_,?_⟩
  · constructor
    · rintro ⟨v,hv⟩
      have hp : models (expanded G) (valuation (point v)) := by
        rw [valuation_point]; exact hv
      exact ⟨(point v).x,((cnf_model_iff G hfree _).mp hp).1⟩
    · rintro ⟨x,hx⟩
      exact ⟨valuation (extend x .zero),(cnf_model_iff G hfree _).mpr
        (RiemannR203.model_extend _ x .zero hx)⟩
  · intro p
    rw [cnf_model_iff G hfree]
    constructor
    · intro hp
      exact ⟨hp.1,RiemannR203.extend_label_of_model _ p hp⟩
    · rintro ⟨hx,he⟩
      rw [← he]
      exact RiemannR203.model_extend _ p.x (label p) hx
  · intro d
    have he : (∀ p, models (expanded G) (valuation p) ↔
        models (expanded G) (valuation (translate p d))) ↔
        RiemannR203.preserves (original G) d := by
      unfold RiemannR203.preserves
      simp only [cnf_model_iff G hfree]
    exact he.trans (RiemannR203.stabilizer_dichotomy _ d)
  · intro w n d
    exact RiemannR217Bridge.misothy_r50_joint_proof_budgets G w n d hfree

end RiemannR218

#print axioms RiemannR218.point_valuation
#print axioms RiemannR218.valuation_point
#print axioms RiemannR218.extra_models_iff
#print axioms RiemannR218.original_models_iff
#print axioms RiemannR218.cnf_model_iff
#print axioms RiemannR218.extensions_length
#print axioms RiemannR218.extensions_mem
#print axioms RiemannR218.extensions_nodup
#print axioms RiemannR218.cnf_enumeration
#print axioms RiemannR218.misothy_rigidity_theorem
