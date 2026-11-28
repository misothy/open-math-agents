import R213

/-! R250: monotone rule networks compiled into certified positive unit
selection. Exact conflict equivalence, individual RUP and budget. The
finite fanout compiler and occurrence counts are separate written proofs. -/
namespace RiemannR250
open RiemannR213

inductive Reach (n : Nat) (I : Nat → Prop)
    (W : Nat → Nat → Prop) (G : Nat → Nat → Nat → Prop) : Nat → Prop where
  | chosen (i : Nat) : i < n → I i → Reach n I W G i
  | wire (a b : Nat) : W a b → Reach n I W G a → Reach n I W G b
  | gate (a b z : Nat) : G a b z → Reach n I W G a → Reach n I W G b → Reach n I W G z

inductive Formula (n : Nat) (I : Nat → Prop)
    (W : Nat → Nat → Prop) (G : Nat → Nat → Nat → Prop) (o : Nat) : CNF where
  | gadget (i : Nat) (hi : i < n) (b : Bool) :
      Formula n I W G o [pos (.p i),(.a i,b)]
  | linkL (i : Nat) (hi : i < n) :
      Formula n I W G o [neg (.p i),pos (.b i)]
  | linkR (i : Nat) (hi : i < n) :
      Formula n I W G o [neg (.p i),pos (.t i)]
  | guard (i : Nat) (hi : i < n) :
      Formula n I W G o [pos (.x i),neg (.b i),neg (.t i)]
  | wire (a b : Nat) (h : W a b) :
      Formula n I W G o [neg (.x a),pos (.x b)]
  | gate (a b z : Nat) (h : G a b z) :
      Formula n I W G o [pos (.x z),neg (.x a),neg (.x b)]
  | final : Formula n I W G o [neg (.x o)]
  | selected (i : Nat) (hi : i < n) (h : I i) :
      Formula n I W G o [pos (.p i)]

def Known (n : Nat) (I : Nat → Prop) (W : Nat → Nat → Prop)
    (G : Nat → Nat → Nat → Prop) : Lit → Prop
  | (.p i,true) => i < n ∧ I i
  | (.b i,true) => i < n ∧ I i
  | (.t i,true) => i < n ∧ I i
  | (.x i,true) => Reach n I W G i
  | (.x i,false) => ¬ Reach n I W G i
  | _ => False

theorem known_consistent (n : Nat) (I : Nat → Prop) (W : Nat → Nat → Prop)
    (G : Nat → Nat → Nat → Prop) : Consistent (Known n I W G) := by
  rintro ⟨v,b⟩ h1 h2
  cases v <;> cases b <;> simp [Known,RiemannR213.flip] at h1 h2
  all_goals first | exact h1 h2 | exact h2 h1

theorem forward {n I W G o z} (h : Reach n I W G z) :
    UP (Formula n I W G o) (pos (.x z)) := by
  induction h with
  | chosen i hi hs =>
    have hp := up_unit (Formula.selected (W:=W) (G:=G) (o:=o) i hi hs)
    exact up_ternary (Formula.guard i hi)
      (up_binary (Formula.linkL i hi) hp) (up_binary (Formula.linkR i hi) hp)
  | wire a b h _ ih => exact up_binary (Formula.wire a b h) ih
  | gate a b z h _ _ ih1 ih2 => exact up_ternary (Formula.gate a b z h) ih1 ih2

theorem safe (n : Nat) (I : Nat → Prop) (W : Nat → Nat → Prop)
    (G : Nat → Nat → Nat → Prop) (o : Nat) (hn : ¬ Reach n I W G o) :
    ∀ c, Formula n I W G o c → Safe (Known n I W G) c := by
  classical
  intro c hc
  cases hc with
  | gadget i hi b =>
    by_cases h : I i
    · exact Or.inl ⟨pos (.p i),by simp,hi,h⟩
    · exact Or.inr ⟨pos (.p i),by simp,(.a i,b),by simp,by simp [pos],
        by simp [Known,RiemannR213.flip,pos],by cases b <;> simp [Known,RiemannR213.flip]⟩
  | linkL i hi =>
    by_cases h : I i
    · exact Or.inl ⟨pos (.b i),by simp,hi,h⟩
    · exact Or.inr ⟨neg (.p i),by simp,pos (.b i),by simp,by simp [neg,pos],
        by simp [Known,RiemannR213.flip,neg,h],by simp [Known,RiemannR213.flip,pos]⟩
  | linkR i hi =>
    by_cases h : I i
    · exact Or.inl ⟨pos (.t i),by simp,hi,h⟩
    · exact Or.inr ⟨neg (.p i),by simp,pos (.t i),by simp,by simp [neg,pos],
        by simp [Known,RiemannR213.flip,neg,h],by simp [Known,RiemannR213.flip,pos]⟩
  | guard i hi =>
    by_cases h : I i
    · exact Or.inl ⟨pos (.x i),by simp,Reach.chosen i hi h⟩
    · exact Or.inr ⟨neg (.b i),by simp,neg (.t i),by simp,by simp [neg],
        by simp [Known,RiemannR213.flip,neg,h],by simp [Known,RiemannR213.flip,neg,h]⟩
  | wire a b h =>
    by_cases ha : Reach n I W G a
    · exact Or.inl ⟨pos (.x b),by simp,Reach.wire a b h ha⟩
    · exact Or.inl ⟨neg (.x a),by simp,ha⟩
  | gate a b z h =>
    by_cases ha : Reach n I W G a
    · by_cases hb : Reach n I W G b
      · exact Or.inl ⟨pos (.x z),by simp,Reach.gate a b z h ha hb⟩
      · exact Or.inl ⟨neg (.x b),by simp,hb⟩
    · exact Or.inl ⟨neg (.x a),by simp,ha⟩
  | final => exact Or.inl ⟨neg (.x o),by simp,hn⟩
  | selected i hi h => exact Or.inl ⟨pos (.p i),by simp,hi,h⟩

theorem circuit_conflict_iff (n : Nat) (I : Nat → Prop) (W : Nat → Nat → Prop)
    (G : Nat → Nat → Nat → Prop) (o : Nat) :
    Conflict (Formula n I W G o) ↔ Reach n I W G o := by
  classical
  constructor
  · intro hc
    by_cases hn : Reach n I W G o
    · exact hn
    · exact False.elim (safe_no_conflict _ _ (known_consistent n I W G) (safe n I W G o hn) hc)
  · intro h
    exact ⟨pos (.x o),forward h,up_unit Formula.final⟩

theorem candidate_rup (n : Nat) (W : Nat → Nat → Prop)
    (G : Nat → Nat → Nat → Prop) (o i : Nat) (hi : i < n) :
    Conflict (fun c => Formula n (fun _ => False) W G o c ∨ c = [neg (.p i)]) := by
  let F : CNF := fun c => Formula n (fun _ => False) W G o c ∨ c = [neg (.p i)]
  have hp : UP F (neg (.p i)) := up_unit (Or.inr rfl)
  have ha : UP F (pos (.a i)) := up_binary (Or.inl (Formula.gadget i hi true)) hp
  have hb : UP F (neg (.a i)) := up_binary (Or.inl (Formula.gadget i hi false)) hp
  exact ⟨pos (.a i),ha,hb⟩

theorem candidate_resolution (i : Nat) :
    Resolves (.a i) [pos (.p i),pos (.a i)] [pos (.p i),neg (.a i)] [pos (.p i)] := by
  refine ⟨by simp,by simp,?_⟩
  rintro ⟨v,b⟩
  cases v <;> cases b <;> simp [pos,neg]

theorem budget_iff (n k : Nat) (W : Nat → Nat → Prop)
    (G : Nat → Nat → Nat → Prop) (o : Nat) :
    (∃ L : List Nat, L.length ≤ k ∧ Conflict (Formula n (fun i => i ∈ L) W G o)) ↔
    (∃ L : List Nat, L.length ≤ k ∧ Reach n (fun i => i ∈ L) W G o) := by
  constructor <;> rintro ⟨L,hL,h⟩
  · exact ⟨L,hL,(circuit_conflict_iff n _ W G o).mp h⟩
  · exact ⟨L,hL,(circuit_conflict_iff n _ W G o).mpr h⟩

end RiemannR250

#print axioms RiemannR250.known_consistent
#print axioms RiemannR250.forward
#print axioms RiemannR250.safe
#print axioms RiemannR250.circuit_conflict_iff
#print axioms RiemannR250.candidate_rup
#print axioms RiemannR250.candidate_resolution
#print axioms RiemannR250.budget_iff
