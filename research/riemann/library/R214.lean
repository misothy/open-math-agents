import R213

/-! R214: RUP-strengthened R55. Every offered positive unit has
a one-step resolution proof and is individually RUP in the original CNF.
A two-copy gate prevents premature backwards unit propagation.
The exact reduction and cost equivalence are proved for every selection. -/
namespace RiemannR214
open RiemannR213

-- x e is the element gate; b e and a (s+e) are its two fresh copies.
-- a i for i<s is the independent local resolution witness.
inductive RUPFormula (s m : Nat) (S : Nat → Nat → Prop) (I : Nat → Prop) : CNF where
  | gadget (i : Nat) (hi : i < s) (b : Bool) :
      RUPFormula s m S I [pos (.p i),(.a i,b)]
  | linkL (i e : Nat) (hi : i < s) (he : e ≤ m) (h : S i e) :
      RUPFormula s m S I [neg (.p i),pos (.b e)]
  | linkR (i e : Nat) (hi : i < s) (he : e ≤ m) (h : S i e) :
      RUPFormula s m S I [neg (.p i),pos (.a (s+e))]
  | copyL (e : Nat) (he : e ≤ m) :
      RUPFormula s m S I [neg (.x e),pos (.b e)]
  | copyR (e : Nat) (he : e ≤ m) :
      RUPFormula s m S I [neg (.x e),pos (.a (s+e))]
  | copyForward (e : Nat) (he : e ≤ m) :
      RUPFormula s m S I [pos (.x e),neg (.b e),neg (.a (s+e))]
  | gateLeft (j : Nat) (hj : j < m) :
      RUPFormula s m S I [neg (pref (j+1)),pos (pref j)]
  | gateRight (j : Nat) (hj : j < m) :
      RUPFormula s m S I [neg (pref (j+1)),pos (.x (j+1))]
  | gateForward (j : Nat) (hj : j < m) :
      RUPFormula s m S I [pos (pref (j+1)),neg (pref j),neg (.x (j+1))]
  | final : RUPFormula s m S I [neg (pref m)]
  | selected (i : Nat) (hi : i < s) (h : I i) :
      RUPFormula s m S I [pos (.p i)]

def PrefixCovered (s : Nat) (S : Nat → Nat → Prop) (I : Nat → Prop) (j : Nat) : Prop :=
  ∀ e ≤ j, Covered s S I e

def K (s : Nat) (S : Nat → Nat → Prop) (I : Nat → Prop) : Lit → Prop
  | (.p i,true) => i < s ∧ I i
  | (.p _,false) => False
  | (.a i,true) => ∃ e, i = s+e ∧ Covered s S I e
  | (.a _,false) => False
  | (.b e,true) => Covered s S I e
  | (.b _,false) => False
  | (.x e,true) => Covered s S I e
  | (.x e,false) => ¬ Covered s S I e
  | (.t j,true) => PrefixCovered s S I j
  | (.t j,false) => ¬ PrefixCovered s S I j

theorem k_consistent (s : Nat) (S : Nat → Nat → Prop) (I : Nat → Prop) :
    Consistent (K s S I) := by
  rintro ⟨v,b⟩ h1 h2
  cases v <;> cases b <;> simp [K,RiemannR213.flip] at h1 h2
  all_goals first | exact h1 h2 | exact h2 h1

theorem pref_true_iff (s : Nat) (S : Nat → Nat → Prop) (I : Nat → Prop) (j : Nat) :
    K s S I (pos (pref j)) ↔ PrefixCovered s S I j := by
  cases j with
  | zero =>
    change Covered s S I 0 ↔ ∀ e ≤ 0, Covered s S I e
    constructor
    · intro h e he
      have hh : e=0 := by omega
      rw [hh]; exact h
    · intro h; exact h 0 (by omega)
  | succ j => rfl

theorem pref_false_iff (s : Nat) (S : Nat → Nat → Prop) (I : Nat → Prop) (j : Nat) :
    K s S I (neg (pref j)) ↔ ¬ PrefixCovered s S I j := by
  cases j with
  | zero =>
    change (¬ Covered s S I 0) ↔ ¬ (∀ e ≤ 0, Covered s S I e)
    constructor
    · intro h h'; exact h (h' 0 (by omega))
    · intro h h'; apply h; intro e he
      have hh : e=0 := by omega
      rw [hh]; exact h'
  | succ j => rfl

theorem cover_conflict_rup (s m : Nat) (S : Nat → Nat → Prop) (I : Nat → Prop)
    (h : PrefixCovered s S I m) : Conflict (RUPFormula s m S I) := by
  have hx : ∀ e ≤ m, UP (RUPFormula s m S I) (pos (.x e)) := by
    intro e he
    obtain ⟨i,hi,hs,hm⟩ := h e he
    have hp := up_unit (RUPFormula.selected (m:=m) (S:=S) i hi hs)
    have hL := up_binary (RUPFormula.linkL (I:=I) i e hi he hm) hp
    have hR := up_binary (RUPFormula.linkR (I:=I) i e hi he hm) hp
    exact up_ternary (RUPFormula.copyForward e he) hL hR
  have ht : ∀ j ≤ m, UP (RUPFormula s m S I) (pos (pref j)) := by
    intro j
    induction j with
    | zero => exact hx 0
    | succ j ih =>
      intro hj
      exact up_ternary (RUPFormula.gateForward j (by omega)) (ih (by omega)) (hx (j+1) hj)
  exact ⟨pos (pref m), ht m (by omega), up_unit RUPFormula.final⟩

theorem rup_noncover_safe (s m : Nat) (S : Nat → Nat → Prop) (I : Nat → Prop)
    (hn : ¬ PrefixCovered s S I m) :
    ∀ c, RUPFormula s m S I c → Safe (K s S I) c := by
  classical
  intro c hc
  cases hc with
  | gadget i hi b =>
    by_cases h : I i
    · exact Or.inl ⟨pos (.p i),by simp,hi,h⟩
    · right
      refine ⟨pos (.p i),by simp,(.a i,b),by simp,by simp [pos],?_,?_⟩
      · simp [K,RiemannR213.flip,pos]
      · cases b
        · change ¬ ∃ e, i=s+e ∧ Covered s S I e
          rintro ⟨e,he,_⟩; omega
        · simp [K,RiemannR213.flip]
  | linkL i e hi he h =>
    by_cases hcov : Covered s S I e
    · exact Or.inl ⟨pos (.b e),by simp,hcov⟩
    · have hnot : ¬ (i<s ∧ I i) := fun hs => hcov ⟨i,hs.1,hs.2,h⟩
      exact Or.inr ⟨neg (.p i),by simp,pos (.b e),by simp,by simp [neg,pos],hnot,by simp [K,RiemannR213.flip,pos]⟩
  | linkR i e hi he h =>
    by_cases hcov : Covered s S I e
    · exact Or.inl ⟨pos (.a (s+e)),by simp,e,rfl,hcov⟩
    · have hnot : ¬ (i<s ∧ I i) := fun hs => hcov ⟨i,hs.1,hs.2,h⟩
      exact Or.inr ⟨neg (.p i),by simp,pos (.a (s+e)),by simp,by simp [neg,pos],hnot,by simp [K,RiemannR213.flip,pos]⟩
  | copyL e he =>
    by_cases h : Covered s S I e
    · exact Or.inl ⟨pos (.b e),by simp,h⟩
    · exact Or.inl ⟨neg (.x e),by simp,h⟩
  | copyR e he =>
    by_cases h : Covered s S I e
    · exact Or.inl ⟨pos (.a (s+e)),by simp,e,rfl,h⟩
    · exact Or.inl ⟨neg (.x e),by simp,h⟩
  | copyForward e he =>
    by_cases h : Covered s S I e
    · exact Or.inl ⟨pos (.x e),by simp,h⟩
    · right
      refine ⟨neg (.b e),by simp,neg (.a (s+e)),by simp,by simp [neg],h,?_⟩
      change ¬ ∃ j, s+e=s+j ∧ Covered s S I j
      rintro ⟨j,hj,hcov⟩
      have hh : e=j := by omega
      exact h (hh.symm ▸ hcov)
  | gateLeft j hj =>
    by_cases h : PrefixCovered s S I (j+1)
    · exact Or.inl ⟨pos (pref j),by simp,(pref_true_iff s S I j).mpr (fun e he => h e (by omega))⟩
    · exact Or.inl ⟨neg (pref (j+1)),by simp,(pref_false_iff s S I _).mpr h⟩
  | gateRight j hj =>
    by_cases h : PrefixCovered s S I (j+1)
    · exact Or.inl ⟨pos (.x (j+1)),by simp,h _ (by omega)⟩
    · exact Or.inl ⟨neg (pref (j+1)),by simp,(pref_false_iff s S I _).mpr h⟩
  | gateForward j hj =>
    by_cases h : PrefixCovered s S I j
    · by_cases h' : Covered s S I (j+1)
      · have hall : PrefixCovered s S I (j+1) := by
          intro e he
          by_cases he' : e ≤ j
          · exact h e he'
          · have hh : e=j+1 := by omega
            rw [hh]; exact h'
        exact Or.inl ⟨pos (pref (j+1)),by simp,(pref_true_iff s S I _).mpr hall⟩
      · exact Or.inl ⟨neg (.x (j+1)),by simp,h'⟩
    · exact Or.inl ⟨neg (pref j),by simp,(pref_false_iff s S I j).mpr h⟩
  | final =>
    exact Or.inl ⟨neg (pref m),by simp,(pref_false_iff s S I m).mpr hn⟩
  | selected i hi h =>
    exact Or.inl ⟨pos (.p i),by simp,hi,h⟩

/-- Strengthening of R55: the exact same cover/UP equivalence, with
individually RUP positive units and one-step ordinary resolution proofs. -/
theorem misothy_rup_core_iff (s m : Nat) (S : Nat → Nat → Prop) (I : Nat → Prop) :
    Conflict (RUPFormula s m S I) ↔ PrefixCovered s S I m := by
  classical
  constructor
  · intro hc
    by_cases h : PrefixCovered s S I m
    · exact h
    · exact False.elim (safe_no_conflict _ _ (k_consistent s S I) (rup_noncover_safe s m S I h) hc)
  · exact cover_conflict_rup s m S I

theorem one_step_certificate (i : Nat) :
    Resolves (.a i) [pos (.p i),pos (.a i)] [pos (.p i),neg (.a i)] [pos (.p i)] := by
  refine ⟨by simp,by simp,?_⟩
  rintro ⟨v,b⟩
  cases v <;> cases b <;> simp [pos,neg]

/-- Every candidate unit passes RUP with respect to the ORIGINAL formula,
not merely after adding other selected units. -/
theorem candidate_is_rup (s m : Nat) (S : Nat → Nat → Prop) (i : Nat) (hi : i<s) :
    Conflict (fun c => RUPFormula s m S (fun _ => False) c ∨ c = [neg (.p i)]) := by
  let F : CNF := fun c => RUPFormula s m S (fun _ => False) c ∨ c = [neg (.p i)]
  have hp : UP F (neg (.p i)) := up_unit (Or.inr rfl)
  have ha : UP F (pos (.a i)) := up_binary (Or.inl (RUPFormula.gadget i hi true)) hp
  have hb : UP F (neg (.a i)) := up_binary (Or.inl (RUPFormula.gadget i hi false)) hp
  exact ⟨pos (.a i),ha,hb⟩

theorem sat_is_closed (F : CNF) (A : Var → Bool) (hs : Satisfies F A) :
    Closed F (fun l => A l.1 = l.2) := by
  classical
  intro c hc l hl h
  obtain ⟨a,ha,hta⟩ := hs c hc
  by_cases he : a=l
  · exact he ▸ hta
  · have hf := h a ha he
    change A a.1 = !a.2 at hf
    rw [hta] at hf
    cases hb : a.2 <;> simp [hb] at hf

theorem conflict_unsat (F : CNF) (hc : Conflict F) : ¬ ∃ A, Satisfies F A := by
  rintro ⟨A,hs⟩
  obtain ⟨l,h1,h2⟩ := hc
  have hk := sat_is_closed F A hs
  have ht := h1 _ hk
  have hf := h2 _ hk
  change A l.1 = !l.2 at hf
  rw [ht] at hf
  cases hb : l.2 <;> simp [hb] at hf

theorem rup_original_unsat (s m : Nat) (S : Nat → Nat → Prop)
    (h : ∀ e ≤ m, ∃ i < s, S i e) :
    ¬ ∃ A, Satisfies (RUPFormula s m S (fun _ => False)) A := by
  rintro ⟨A,hs⟩
  have hall : PrefixCovered s S (fun _ => True) m := by
    intro e he
    obtain ⟨i,hi,hm⟩ := h e he
    exact ⟨i,hi,trivial,hm⟩
  have hsat : Satisfies (RUPFormula s m S (fun _ => True)) A := by
    intro c hc
    cases hc with
    | gadget i hi b => exact hs _ (RUPFormula.gadget i hi b)
    | linkL i e hi he h => exact hs _ (RUPFormula.linkL i e hi he h)
    | linkR i e hi he h => exact hs _ (RUPFormula.linkR i e hi he h)
    | copyL e he => exact hs _ (RUPFormula.copyL e he)
    | copyR e he => exact hs _ (RUPFormula.copyR e he)
    | copyForward e he => exact hs _ (RUPFormula.copyForward e he)
    | gateLeft j hj => exact hs _ (RUPFormula.gateLeft j hj)
    | gateRight j hj => exact hs _ (RUPFormula.gateRight j hj)
    | gateForward j hj => exact hs _ (RUPFormula.gateForward j hj)
    | final => exact hs _ RUPFormula.final
    | selected i hi _ =>
      have hp := hs _ (RUPFormula.gadget i hi (!(A (.a i))))
      obtain ⟨l,hl,hv⟩ := hp
      simp at hl
      rcases hl with hh | hh
      · exact ⟨pos (.p i),by simp,hh ▸ hv⟩
      · rw [hh] at hv
        change A (.a i) = !(A (.a i)) at hv
        cases ha : A (.a i) <;> simp [ha] at hv
  exact conflict_unsat _ (cover_conflict_rup s m S _ hall) ⟨A,hsat⟩

theorem rup_budget_equivalence (s m k : Nat) (S : Nat → Nat → Prop) :
    (∃ L : List Nat, L.length ≤ k ∧
      Conflict (RUPFormula s m S (fun i => i ∈ L))) ↔
    (∃ L : List Nat, L.length ≤ k ∧
      PrefixCovered s S (fun i => i ∈ L) m) := by
  constructor <;> rintro ⟨L,hL,h⟩
  · exact ⟨L,hL,(misothy_rup_core_iff s m S _).mp h⟩
  · exact ⟨L,hL,(misothy_rup_core_iff s m S _).mpr h⟩

end RiemannR214

#print axioms RiemannR214.misothy_rup_core_iff
#print axioms RiemannR214.candidate_is_rup
#print axioms RiemannR214.one_step_certificate
#print axioms RiemannR214.rup_original_unsat
#print axioms RiemannR214.rup_budget_equivalence
#print axioms RiemannR214.rup_noncover_safe
#print axioms RiemannR214.conflict_unsat
