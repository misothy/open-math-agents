import Std

/-! R213: original R55, exact unit-propagation reduction.
Clauses are sets represented by lists without duplicate literals.
UP is the least literal predicate closed under the unit-clause rule.
The index m is the LAST universe element, so the universe is 0..m. -/
namespace RiemannR213

inductive Var where
  | p : Nat → Var
  | a : Nat → Var
  | b : Nat → Var
  | x : Nat → Var
  | t : Nat → Var
  deriving DecidableEq

abbrev Lit := Var × Bool
abbrev CNF := List Lit → Prop

def pos (v : Var) : Lit := (v,true)
def neg (v : Var) : Lit := (v,false)
def flip (l : Lit) : Lit := (l.1,!l.2)

def pref : Nat → Var
  | 0 => .x 0
  | j+1 => .t (j+1)

def Closed (F : CNF) (K : Lit → Prop) : Prop :=
  ∀ c, F c → ∀ l ∈ c, (∀ a ∈ c, a ≠ l → K (flip a)) → K l

def UP (F : CNF) (l : Lit) : Prop := ∀ K, Closed F K → K l

def Conflict (F : CNF) : Prop := ∃ l, UP F l ∧ UP F (flip l)

theorem up_closed (F : CNF) : Closed F (UP F) := by
  intro c hc l hl h K hk
  exact hk c hc l hl (fun a ha hn => h a ha hn K hk)

def Safe (K : Lit → Prop) (c : List Lit) : Prop :=
  (∃ l ∈ c, K l) ∨
  ∃ l ∈ c, ∃ l' ∈ c, l ≠ l' ∧ ¬K (flip l) ∧ ¬K (flip l')

def Consistent (K : Lit → Prop) : Prop := ∀ l, K l → ¬ K (flip l)

theorem safe_closed (F : CNF) (K : Lit → Prop)
    (hk : Consistent K) (hs : ∀ c, F c → Safe K c) : Closed F K := by
  classical
  intro c hc l hl h
  rcases hs c hc with ⟨a,ha,hta⟩ | ⟨a,ha,b,hb,hab,hna,hnb⟩
  · by_cases he : a = l
    · exact he ▸ hta
    · exact False.elim (hk a hta (h a ha he))
  · by_cases he : a = l
    · exact False.elim (hnb (h b hb (fun e => hab (he.trans e.symm))))
    · exact False.elim (hna (h a ha he))

theorem safe_no_conflict (F : CNF) (K : Lit → Prop)
    (hk : Consistent K) (hs : ∀ c, F c → Safe K c) : ¬ Conflict F := by
  rintro ⟨l,h1,h2⟩
  exact hk l (h1 K (safe_closed F K hk hs)) (h2 K (safe_closed F K hk hs))

-- The four sign combinations are the exact R55 three-step gadget.
inductive Formula (s m : Nat) (S : Nat → Nat → Prop) (I : Nat → Prop) : CNF where
  | gadget (i : Nat) (hi : i < s) (a b : Bool) :
      Formula s m S I [pos (.p i),(.a i,a),(.b i,b)]
  | link (i e : Nat) (hi : i < s) (he : e ≤ m) (h : S i e) :
      Formula s m S I [neg (.p i),pos (.x e)]
  | gateLeft (j : Nat) (hj : j < m) :
      Formula s m S I [neg (pref (j+1)),pos (pref j)]
  | gateRight (j : Nat) (hj : j < m) :
      Formula s m S I [neg (pref (j+1)),pos (.x (j+1))]
  | gateForward (j : Nat) (hj : j < m) :
      Formula s m S I [pos (pref (j+1)),neg (pref j),neg (.x (j+1))]
  | final : Formula s m S I [neg (pref m)]
  | selected (i : Nat) (hi : i < s) (h : I i) :
      Formula s m S I [pos (.p i)]

def Covered (s : Nat) (S : Nat → Nat → Prop) (I : Nat → Prop) (e : Nat) : Prop :=
  ∃ i, i < s ∧ I i ∧ S i e

theorem up_unit {F : CNF} {l : Lit} (h : F [l]) : UP F l := by
  apply up_closed F [l] h l (by simp)
  intro a ha hn
  exact False.elim (hn (by simpa using ha))

theorem up_binary {F : CNF} {l a : Lit} (h : F [a,l]) (ha : UP F (flip a)) :
    UP F l := by
  apply up_closed F [a,l] h l (by simp)
  intro b hb hn
  simp at hb
  rcases hb with he | he
  · rw [he]; exact ha
  · exact False.elim (hn he)

theorem up_ternary {F : CNF} {l a b : Lit} (h : F [l,a,b])
    (ha : UP F (flip a)) (hb : UP F (flip b)) : UP F l := by
  apply up_closed F [l,a,b] h l (by simp)
  intro u hu hn
  simp at hu
  rcases hu with he | he | he
  · exact False.elim (hn he)
  · rw [he]; exact ha
  · rw [he]; exact hb

theorem cover_conflict (s m : Nat) (S : Nat → Nat → Prop) (I : Nat → Prop)
    (h : ∀ e ≤ m, Covered s S I e) : Conflict (Formula s m S I) := by
  have hx : ∀ e ≤ m, UP (Formula s m S I) (pos (.x e)) := by
    intro e he
    obtain ⟨i,hi,hs,hm⟩ := h e he
    exact up_binary (Formula.link i e hi he hm) (up_unit (Formula.selected i hi hs))
  have ht : ∀ j ≤ m, UP (Formula s m S I) (pos (pref j)) := by
    intro j
    induction j with
    | zero => exact hx 0
    | succ j ih =>
      intro hj
      exact up_ternary (Formula.gateForward j (by omega)) (ih (by omega)) (hx (j+1) hj)
  exact ⟨pos (pref m), ht m (by omega), up_unit Formula.final⟩

-- A closed, consistent partial valuation for the least uncovered element.
def Known (s e0 : Nat) (S : Nat → Nat → Prop) (I : Nat → Prop) : Lit → Prop
  | (.p i,true) => i < s ∧ I i
  | (.p i,false) => S i e0
  | (.x e,true) => Covered s S I e
  | (.x e,false) => e = e0
  | (.t j,true) => j < e0
  | (.t j,false) => e0 ≤ j
  | (.a _,_) => False
  | (.b _,_) => False

theorem known_consistent (s e0 : Nat) (S : Nat → Nat → Prop) (I : Nat → Prop)
    (hm : ¬ Covered s S I e0) : Consistent (Known s e0 S I) := by
  rintro ⟨v,b⟩ h1 h2
  cases v <;> cases b <;> simp [Known,flip] at h1 h2
  all_goals first | exact hm ⟨_,h2.1,h2.2,h1⟩ | exact hm ⟨_,h1.1,h1.2,h2⟩ | subst_vars; exact hm h1 | subst_vars; exact hm h2 | omega

theorem pref_known_true (s e0 : Nat) (S : Nat → Nat → Prop) (I : Nat → Prop)
    (hbefore : ∀ e < e0, Covered s S I e) (j : Nat) (hj : j < e0) :
    Known s e0 S I (pos (pref j)) := by
  cases j with
  | zero => exact hbefore 0 hj
  | succ j => exact hj

theorem pref_known_false (s e0 : Nat) (S : Nat → Nat → Prop) (I : Nat → Prop)
    (j : Nat) (hj : e0 ≤ j) :
    Known s e0 S I (neg (pref j)) := by
  cases j with
  | zero => exact (by omega : 0 = e0)
  | succ j => exact hj

theorem noncover_no_conflict (s m e0 : Nat) (S : Nat → Nat → Prop) (I : Nat → Prop)
    (he : e0 ≤ m) (hm : ¬ Covered s S I e0)
    (hb : ∀ e < e0, Covered s S I e) : ¬ Conflict (Formula s m S I) := by
  classical
  apply safe_no_conflict _ (Known s e0 S I) (known_consistent s e0 S I hm)
  intro c hc
  cases hc with
  | gadget i hi a b =>
    right
    refine ⟨(.a i,a),by simp,(.b i,b),by simp,?_,?_,?_⟩
    · simp
    · simp [Known,flip]
    · simp [Known,flip]
  | link i e hi he' h =>
    by_cases hcov : Covered s S I e
    · exact Or.inl ⟨pos (.x e),by simp,hcov⟩
    · by_cases hmem : S i e0
      · exact Or.inl ⟨neg (.p i),by simp,hmem⟩
      · have hnot : ¬ (i < s ∧ I i) := fun hsel => hcov ⟨i,hsel.1,hsel.2,h⟩
        have hne : e ≠ e0 := fun h' => hmem (h' ▸ h)
        exact Or.inr ⟨neg (.p i),by simp,pos (.x e),by simp,by simp [neg,pos],
          hnot,hne⟩
  | gateLeft j hj =>
    by_cases h : j+1 < e0
    · exact Or.inl ⟨pos (pref j),by simp,pref_known_true s e0 S I hb j (by omega)⟩
    · exact Or.inl ⟨neg (pref (j+1)),by simp,pref_known_false s e0 S I _ (by omega)⟩
  | gateRight j hj =>
    by_cases h : j+1 < e0
    · exact Or.inl ⟨pos (.x (j+1)),by simp,hb _ h⟩
    · exact Or.inl ⟨neg (pref (j+1)),by simp,pref_known_false s e0 S I _ (by omega)⟩
  | gateForward j hj =>
    by_cases h : j+1 < e0
    · exact Or.inl ⟨pos (pref (j+1)),by simp,pref_known_true s e0 S I hb _ h⟩
    · by_cases h' : e0 ≤ j
      · exact Or.inl ⟨neg (pref j),by simp,pref_known_false s e0 S I _ h'⟩
      · exact Or.inl ⟨neg (.x (j+1)),by simp,(by omega : j+1 = e0)⟩
  | final =>
    exact Or.inl ⟨neg (pref m),by simp,pref_known_false s e0 S I m he⟩
  | selected i hi h =>
    exact Or.inl ⟨pos (.p i),by simp,hi,h⟩

theorem first_missing (P : Nat → Prop) (m : Nat) (h : ¬ ∀ e ≤ m, P e) :
    ∃ e0 ≤ m, ¬ P e0 ∧ ∀ e < e0, P e := by
  classical
  induction m with
  | zero =>
    exact ⟨0,by omega,fun hp => h (fun e he => (by omega : e = 0) ▸ hp),fun e he => False.elim (by omega)⟩
  | succ m ih =>
    by_cases hp : ∀ e ≤ m, P e
    · have hlast : ¬ P (m+1) := by
        intro hl
        apply h
        intro e he
        by_cases he' : e ≤ m
        · exact hp e he'
        · have hh : e = m+1 := by omega
          rw [hh]; exact hl
      exact ⟨m+1,by omega,hlast,fun e he => hp e (by omega)⟩
    · obtain ⟨e,he,hn,hb⟩ := ih hp
      exact ⟨e,by omega,hn,hb⟩

/-- R55.A: the exact original 3-CNF gadget has a UP conflict if and only
if the selected sets cover every universe element. -/
theorem misothy_certified_unit_core_iff (s m : Nat)
    (S : Nat → Nat → Prop) (I : Nat → Prop) :
    Conflict (Formula s m S I) ↔ ∀ e ≤ m, Covered s S I e := by
  classical
  constructor
  · intro hc
    by_cases h : ∀ e ≤ m, Covered s S I e
    · exact h
    · obtain ⟨e,he,hm,hb⟩ := first_missing (Covered s S I) m h
      exact False.elim (noncover_no_conflict s m e S I he hm hb hc)
  · exact cover_conflict s m S I

-- The given certificates are ordinary binary resolution, not UP.
def Resolves (v : Var) (c d out : List Lit) : Prop :=
  pos v ∈ c ∧ neg v ∈ d ∧
  ∀ l, l ∈ out ↔ (l ∈ c ∧ l ≠ pos v) ∨ (l ∈ d ∧ l ≠ neg v)

theorem certified_resolution_three (i : Nat) :
    Resolves (.b i) [pos (.p i),pos (.a i),pos (.b i)]
      [pos (.p i),pos (.a i),neg (.b i)] [pos (.p i),pos (.a i)] ∧
    Resolves (.b i) [pos (.p i),neg (.a i),pos (.b i)]
      [pos (.p i),neg (.a i),neg (.b i)] [pos (.p i),neg (.a i)] ∧
    Resolves (.a i) [pos (.p i),pos (.a i)] [pos (.p i),neg (.a i)] [pos (.p i)] := by
  constructor
  · refine ⟨by simp,by simp,?_⟩
    rintro ⟨v,b⟩
    cases v <;> cases b <;> simp [pos,neg]
  · constructor
    · refine ⟨by simp,by simp,?_⟩
      rintro ⟨v,b⟩
      cases v <;> cases b <;> simp [pos,neg]
    · refine ⟨by simp,by simp,?_⟩
      rintro ⟨v,b⟩
      cases v <;> cases b <;> simp [pos,neg]

def Satisfies (F : CNF) (A : Var → Bool) : Prop :=
  ∀ c, F c → ∃ l ∈ c, A l.1 = l.2

theorem gadget_forces_p (s m : Nat) (S : Nat → Nat → Prop)
    (I : Nat → Prop) (A : Var → Bool) (hs : Satisfies (Formula s m S I) A)
    (i : Nat) (hi : i < s) : A (.p i) = true := by
  have h := hs _ (Formula.gadget i hi (!(A (.a i))) (!(A (.b i))))
  rcases h with ⟨l,hl,hv⟩
  simp at hl
  rcases hl with h | h | h
  · rw [h] at hv
    exact hv
  · rw [h] at hv
    change A (.a i) = !(A (.a i)) at hv
    cases ha : A (.a i) <;> simp [ha] at hv
  · rw [h] at hv
    change A (.b i) = !(A (.b i)) at hv
    cases hb : A (.b i) <;> simp [hb] at hv

theorem original_unsat_if_union (s m : Nat) (S : Nat → Nat → Prop)
    (h : ∀ e ≤ m, ∃ i < s, S i e) :
    ¬ ∃ A, Satisfies (Formula s m S (fun _ => False)) A := by
  rintro ⟨A,hs⟩
  have hx : ∀ e ≤ m, A (.x e) = true := by
    intro e he
    obtain ⟨i,hi,hm⟩ := h e he
    have hp := gadget_forces_p s m S _ A hs i hi
    obtain ⟨l,hl,hlv⟩ := hs _ (Formula.link i e hi he hm)
    simp at hl
    rcases hl with hl | hl
    · rw [hl] at hlv
      change A (.p i) = false at hlv
      rw [hp] at hlv
      contradiction
    · rw [hl] at hlv
      exact hlv
  have ht : ∀ j ≤ m, A (pref j) = true := by
    intro j
    induction j with
    | zero => exact hx 0
    | succ j ih =>
      intro hj
      have hp := ih (by omega)
      have hq := hx (j+1) hj
      obtain ⟨l,hl,hlv⟩ := hs _ (Formula.gateForward j (by omega))
      simp at hl
      rcases hl with hl | hl | hl
      · rw [hl] at hlv
        exact hlv
      · rw [hl] at hlv
        change A (pref j) = false at hlv
        rw [hp] at hlv
        contradiction
      · rw [hl] at hlv
        change A (.x (j+1)) = false at hlv
        rw [hq] at hlv
        contradiction
  obtain ⟨l,hl,hlv⟩ := hs _ Formula.final
  simp at hl
  rw [hl] at hlv
  change A (pref m) = false at hlv
  rw [ht m (by omega)] at hlv
  contradiction

/-- Selection budget is preserved exactly, using lists of selected indices.
Duplicates can be deleted without affecting membership or increasing length. -/
theorem budget_equivalence (s m k : Nat) (S : Nat → Nat → Prop) :
    (∃ L : List Nat, L.length ≤ k ∧
      Conflict (Formula s m S (fun i => i ∈ L))) ↔
    (∃ L : List Nat, L.length ≤ k ∧
      ∀ e ≤ m, Covered s S (fun i => i ∈ L) e) := by
  constructor <;> rintro ⟨L,hL,h⟩
  · exact ⟨L,hL,(misothy_certified_unit_core_iff s m S _).mp h⟩
  · exact ⟨L,hL,(misothy_certified_unit_core_iff s m S _).mpr h⟩

end RiemannR213

#print axioms RiemannR213.misothy_certified_unit_core_iff
#print axioms RiemannR213.cover_conflict
#print axioms RiemannR213.noncover_no_conflict
#print axioms RiemannR213.safe_no_conflict

#print axioms RiemannR213.certified_resolution_three
#print axioms RiemannR213.gadget_forces_p
#print axioms RiemannR213.original_unsat_if_union
#print axioms RiemannR213.budget_equivalence
