import Std

/-! R216: restriction of bounded DAG resolution derivations without
weakening. Every inference adds at most one clause, and subsumption
never increases width. Clauses are finite sets represented by predicates
with a list cardinality bound. Axioms not used do not affect width. -/
namespace RiemannR216

abbrev Lit (V : Type) := V × Bool
abbrev Clause (V : Type) := Lit V → Prop
abbrev Formula (V : Type) := Clause V → Prop

def flip {V : Type} (p : Lit V) : Lit V := (p.1,!p.2)
def Sub {V : Type} (c d : Clause V) : Prop := ∀ l, c l → d l
def Small {V : Type} (w : Nat) (c : Clause V) : Prop :=
  ∃ L : List (Lit V), L.length ≤ w ∧ ∀ l, c l → l ∈ L
def empty {V : Type} : Clause V := fun _ => False
def resolve {V : Type} (p : Lit V) (c d : Clause V) : Clause V :=
  fun l => (c l ∧ l ≠ p) ∨ (d l ∧ l ≠ flip p)

def Available {V : Type} (F : Formula V) (w : Nat)
    (D : List (Clause V)) (c : Clause V) : Prop :=
  (F c ∧ Small w c) ∨ c ∈ D

inductive Trace {V : Type} (F : Formula V) (w : Nat) :
    Nat → List (Clause V) → Prop where
  | start : Trace F w 0 []
  | step {n D c d} (p : Lit V) :
      Trace F w n D → Available F w D c → Available F w D d →
      c p → d (flip p) → Small w (resolve p c d) →
      Trace F w (n+1) (resolve p c d :: D)

def Refutes {V : Type} (F : Formula V) (w n : Nat) : Prop :=
  ∃ m D, m ≤ n ∧ Trace F w m D ∧ Available F w D empty

def Survives {V : Type} (rho : V → Option Bool) (c : Clause V) : Prop :=
  ∀ l, c l → rho l.1 ≠ some l.2

def restrict {V : Type} (rho : V → Option Bool) (c : Clause V) : Clause V :=
  fun l => c l ∧ rho l.1 = none

theorem small_sub {V : Type} {w : Nat} {c d : Clause V}
    (h : Sub c d) (hd : Small w d) : Small w c := by
  obtain ⟨L,hL,hm⟩ := hd
  exact ⟨L,hL,fun l hl => hm l (h l hl)⟩

theorem available_cons {V : Type} {F : Formula V} {w : Nat}
    {D : List (Clause V)} {c : Clause V} (e : Clause V)
    (h : Available F w D c) : Available F w (e :: D) c := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (List.mem_cons_of_mem _ h)

theorem available_small {V : Type} {F : Formula V} {w n : Nat}
    {D : List (Clause V)} (h : Trace F w n D)
    {c : Clause V} (hc : Available F w D c) : Small w c := by
  induction h with
  | start => rcases hc with h | h
             · exact h.2
             · simp at h
  | step p h ha hb hp hq hs ih =>
    rcases hc with hc | hc
    · exact hc.2
    · rcases List.mem_cons.mp hc with he | hm
      · rw [he]; exact hs
      · exact ih (Or.inr hm)

def Projects {V : Type} (rho : V → Option Bool)
    (F G : Formula V) (w : Nat) (D E : List (Clause V)) : Prop :=
  ∀ c, Available F w D c → Survives rho c →
    ∃ c', Available G w E c' ∧ Sub c' (restrict rho c)

/-- Local restriction rule: the target can be subsumed by a surviving
parent, or by resolving the projected parents. -/
theorem local_projection {V : Type} (rho : V → Option Bool)
    (p : Lit V) (c d : Clause V)
    (hr : Survives rho (resolve p c d)) :
    (Survives rho c ∧ Sub (restrict rho c) (restrict rho (resolve p c d))) ∨
    (Survives rho d ∧ Sub (restrict rho d) (restrict rho (resolve p c d))) ∨
    (rho p.1 = none ∧ Survives rho c ∧ Survives rho d) := by
  classical
  rcases p with ⟨v,b⟩
  cases hv : rho v with
  | none =>
    right; right
    refine ⟨rfl,?_,?_⟩
    · intro l hl ht
      by_cases he : l = (v,b)
      · subst l; rw [hv] at ht; contradiction
      · exact hr l (Or.inl ⟨hl,he⟩) ht
    · intro l hl ht
      by_cases he : l = flip (v,b)
      · subst l; change rho v = some (!b) at ht
        rw [hv] at ht; contradiction
      · exact hr l (Or.inr ⟨hl,he⟩) ht
  | some a =>
    by_cases h : a = b
    · right; left
      constructor
      · intro l hl ht
        by_cases he : l = flip (v,b)
        · subst l
          change rho v = some (!b) at ht
          rw [hv,h] at ht
          cases b <;> contradiction
        · exact hr l (Or.inr ⟨hl,he⟩) ht
      · intro l hl
        have hn : l ≠ flip (v,b) := by
          intro he; subst l
          have ht := hl.2
          change rho v = none at ht
          rw [hv] at ht; contradiction
        exact ⟨Or.inr ⟨hl.1,hn⟩,hl.2⟩
    · left
      constructor
      · intro l hl ht
        by_cases he : l = (v,b)
        · subst l
          change rho v = some b at ht
          rw [hv] at ht
          exact h (Option.some.inj ht)
        · exact hr l (Or.inl ⟨hl,he⟩) ht
      · intro l hl
        have hn : l ≠ (v,b) := by
          intro he; subst l
          have ht := hl.2
          change rho v = none at ht
          rw [hv] at ht; contradiction
        exact ⟨Or.inl ⟨hl.1,hn⟩,hl.2⟩

theorem restricted_resolution_sub {V : Type} (rho : V → Option Bool)
    (p : Lit V) (c d a b : Clause V)
    (ha : Sub a (restrict rho c)) (hb : Sub b (restrict rho d)) :
    Sub (resolve p a b) (restrict rho (resolve p c d)) := by
  intro l hl
  rcases hl with ⟨hl,hn⟩ | ⟨hl,hn⟩
  · exact ⟨Or.inl ⟨(ha l hl).1,hn⟩,(ha l hl).2⟩
  · exact ⟨Or.inr ⟨(hb l hl).1,hn⟩,(hb l hl).2⟩

theorem simulate_resolution {V : Type} (rho : V → Option Bool)
    (F G : Formula V) (w n : Nat) (D E : List (Clause V))
    (p : Lit V) (c d : Clause V)
    (hE : Trace G w n E) (hproj : Projects rho F G w D E)
    (hc : Available F w D c) (hd : Available F w D d)
    (hs : Small w (resolve p c d))
    (hr : Survives rho (resolve p c d)) :
    ∃ m E', m ≤ n+1 ∧ Trace G w m E' ∧
      (∀ a, Available G w E a → Available G w E' a) ∧
      ∃ a, Available G w E' a ∧ Sub a (restrict rho (resolve p c d)) := by
  classical
  rcases local_projection rho p c d hr with ⟨h,hh⟩ | ⟨h,hh⟩ | ⟨_,h,h'⟩
  · obtain ⟨a,ha,hab⟩ := hproj c hc h
    exact ⟨n,E,by omega,hE,fun _ h => h,a,ha,fun l hl => hh l (hab l hl)⟩
  · obtain ⟨a,ha,hab⟩ := hproj d hd h
    exact ⟨n,E,by omega,hE,fun _ h => h,a,ha,fun l hl => hh l (hab l hl)⟩
  · obtain ⟨a,ha,has⟩ := hproj c hc h
    obtain ⟨b,hb,hbs⟩ := hproj d hd h'
    by_cases hp : a p
    · by_cases hq : b (flip p)
      · have hsub := restricted_resolution_sub rho p c d a b has hbs
        have hsmall : Small w (resolve p a b) :=
          small_sub (fun l hl => (hsub l hl).1) hs
        exact ⟨n+1,resolve p a b :: E,by omega,
          Trace.step p hE ha hb hp hq hsmall,
          fun _ h => available_cons _ h,
          resolve p a b,Or.inr (by simp),hsub⟩
      · exact ⟨n,E,by omega,hE,fun _ h => h,b,hb,
          fun l hl => ⟨Or.inr ⟨(hbs l hl).1,fun he => hq (he ▸ hl)⟩,(hbs l hl).2⟩⟩
    · exact ⟨n,E,by omega,hE,fun _ h => h,a,ha,
        fun l hl => ⟨Or.inl ⟨(has l hl).1,fun he => hp (he ▸ hl)⟩,(has l hl).2⟩⟩

/-- Global DAG simulation: width and total number of resolution
inferences do not increase. A projected line may reuse an earlier line. -/
theorem project_trace {V : Type} (rho : V → Option Bool)
    (F G : Formula V) (w n : Nat) (D : List (Clause V))
    (hax : ∀ c, F c → Survives rho c →
      ∃ a, G a ∧ Sub a (restrict rho c))
    (ht : Trace F w n D) :
    ∃ m E, m ≤ n ∧ Trace G w m E ∧ Projects rho F G w D E := by
  classical
  induction ht with
  | start =>
    refine ⟨0,[],by omega,Trace.start,?_⟩
    intro c hc hs
    rcases hc with ⟨hf,hw⟩ | hm
    · obtain ⟨a,ha,hsub⟩ := hax c hf hs
      exact ⟨a,Or.inl ⟨ha,small_sub (fun l hl => (hsub l hl).1) hw⟩,hsub⟩
    · simp at hm
  | @step n D c d p ht hc hd hp hq hw ih =>
    obtain ⟨m,E,hm,hE,hproj⟩ := ih
    by_cases hs : Survives rho (resolve p c d)
    · obtain ⟨m',E',hm',hE',hkeep,a,ha,hsub⟩ :=
        simulate_resolution rho F G w m D E p c d hE hproj hc hd hw hs
      refine ⟨m',E',by omega,hE',?_⟩
      intro b hb hsur
      rcases hb with hb | hb
      · obtain ⟨b',hb',hsub'⟩ := hproj b (Or.inl hb) hsur
        exact ⟨b',hkeep _ hb',hsub'⟩
      · rcases List.mem_cons.mp hb with he | he
        · subst b; exact ⟨a,ha,hsub⟩
        · obtain ⟨b',hb',hsub'⟩ := hproj b (Or.inr he) hsur
          exact ⟨b',hkeep _ hb',hsub'⟩
    · refine ⟨m,E,by omega,hE,?_⟩
      intro b hb hsur
      rcases hb with hb | hb
      · exact hproj b (Or.inl hb) hsur
      · rcases List.mem_cons.mp hb with he | he
        · subst b; exact False.elim (hs hsur)
        · exact hproj b (Or.inr he) hsur

theorem restriction_refutation {V : Type} (rho : V → Option Bool)
    (F G : Formula V) (w n : Nat)
    (hax : ∀ c, F c → Survives rho c →
      ∃ a, G a ∧ Sub a (restrict rho c))
    (h : Refutes F w n) : Refutes G w n := by
  obtain ⟨m,D,hm,ht,hend⟩ := h
  obtain ⟨m',E,hm',hE,hproj⟩ := project_trace rho F G w m D hax ht
  obtain ⟨a,ha,hsub⟩ := hproj empty hend (fun _ h => False.elim h)
  have he : a = empty := by
    funext l
    apply propext
    exact ⟨fun hl => (hsub l hl).1,False.elim⟩
  exact ⟨m',E,by omega,hE,he ▸ ha⟩

theorem trace_mono {V : Type} {F G : Formula V} {w n : Nat}
    {D : List (Clause V)} (hFG : ∀ c, F c → G c)
    (ht : Trace F w n D) : Trace G w n D := by
  have hav : ∀ D c, Available F w D c → Available G w D c := by
    intro D c h
    rcases h with ⟨hf,hw⟩ | hm
    · exact Or.inl ⟨hFG c hf,hw⟩
    · exact Or.inr hm
  induction ht with
  | start => exact Trace.start
  | step p ht hc hd hp hq hw ih =>
    exact Trace.step p ih (hav _ _ hc) (hav _ _ hd) hp hq hw

/-- Original R51.A: exact equality of the joint feasible length-width
budget region for a uniformly retractable extension. -/
theorem misothy_retractable_resolution_iff {V : Type}
    (rho : V → Option Bool) (G H : Formula V) (w n : Nat)
    (hfree : ∀ c, G c → ∀ l, c l → rho l.1 = none)
    (hsat : ∀ c, H c → ¬ Survives rho c) :
    Refutes (fun c => G c ∨ H c) w n ↔ Refutes G w n := by
  constructor
  · apply restriction_refutation rho _ G w n
    intro c hc hs
    rcases hc with hc | hc
    · exact ⟨c,hc,fun l hl => ⟨hl,hfree c hc l hl⟩⟩
    · exact False.elim (hsat c hc hs)
  · rintro ⟨m,D,hm,ht,hend⟩
    refine ⟨m,D,hm,trace_mono (fun _ h => Or.inl h) ht,?_⟩
    rcases hend with ⟨hf,hw⟩ | he
    · exact Or.inl ⟨Or.inl hf,hw⟩
    · exact Or.inr he

-- The original R50 clauses, not the later split-fibre variant.
inductive R50Var (I : Type) where
  | original : I → R50Var I
  | a : R50Var I
  | b : R50Var I
  | z : I → R50Var I

def positive {V : Type} (v : V) : Lit V := (v,true)
def negative {V : Type} (v : V) : Lit V := (v,false)

def binary {V : Type} (a b : Lit V) : Clause V :=
  fun l => l = a ∨ l = b

def ternary {V : Type} (a b c : Lit V) : Clause V :=
  fun l => l = a ∨ l = b ∨ l = c

inductive R50Extra (I : Type) : Formula (R50Var I) where
  | flags : R50Extra I (binary (negative .a) (negative .b))
  | gateLeft (i : I) : R50Extra I (binary (negative (.z i)) (positive .b))
  | gateRight (i : I) : R50Extra I (binary (negative (.z i)) (positive (.original i)))
  | gateForward (i : I) :
      R50Extra I (ternary (positive (.z i)) (negative .b) (negative (.original i)))

def zeroAux {I : Type} : R50Var I → Option Bool
  | .original _ => none
  | _ => some false

theorem r50_extra_satisfied {I : Type} (c : Clause (R50Var I))
    (h : R50Extra I c) : ¬ Survives zeroAux c := by
  intro hs
  cases h with
  | flags => exact hs (negative .a) (Or.inl rfl) rfl
  | gateLeft i => exact hs (negative (.z i)) (Or.inl rfl) rfl
  | gateRight i => exact hs (negative (.z i)) (Or.inl rfl) rfl
  | gateForward i => exact hs (negative .b) (Or.inr (Or.inl rfl)) rfl

/-- R51.C, resolution part: original R50 has the same feasible
joint inference-count and clause-width budgets as the original CNF,
embedded in the larger variable type. -/
theorem misothy_r50_resolution_iff {I : Type}
    (G : Formula (R50Var I)) (w n : Nat)
    (hfree : ∀ c, G c → ∀ l, c l → zeroAux l.1 = none) :
    Refutes (fun c => G c ∨ R50Extra I c) w n ↔ Refutes G w n :=
  misothy_retractable_resolution_iff zeroAux G (R50Extra I) w n
    hfree r50_extra_satisfied

end RiemannR216

#print axioms RiemannR216.local_projection
#print axioms RiemannR216.simulate_resolution
#print axioms RiemannR216.project_trace
#print axioms RiemannR216.restriction_refutation
#print axioms RiemannR216.misothy_retractable_resolution_iff

#print axioms RiemannR216.r50_extra_satisfied
#print axioms RiemannR216.misothy_r50_resolution_iff
