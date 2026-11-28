import Std

/-! R220: semantic core of original R69 monotone-segment compilation.
For a fixed assignment, each local transition is a function. Reversed
segments are relations, not inverse functions. Interleaving preserves
exactly the per-segment reachability constraints. -/
namespace RiemannR220

abbrev Rel (S : Type) := S → S → Prop

def Exec {S : Type} : List (Rel S) → S → S → Prop
  | [], a, b => a = b
  | r :: rs, a, b => ∃ c, r a c ∧ Exec rs c b

theorem exec_append {S : Type} (rs ts : List (Rel S)) (a b : S) :
    Exec (rs ++ ts) a b ↔ ∃ c, Exec rs a c ∧ Exec ts c b := by
  induction rs generalizing a with
  | nil => simp [Exec]
  | cons r rs ih =>
    change (∃ x, r a x ∧ Exec (rs ++ ts) x b) ↔
      ∃ c, (∃ x, r a x ∧ Exec rs x c) ∧ Exec ts c b
    constructor
    · rintro ⟨x,hx,ht⟩
      obtain ⟨c,hc,hb⟩ := (ih x).mp ht
      exact ⟨c,⟨x,hx,hc⟩,hb⟩
    · rintro ⟨c,⟨x,hx,hc⟩,hb⟩
      exact ⟨x,hx,(ih x).mpr ⟨c,hc,hb⟩⟩

def flipRel {S : Type} (r : Rel S) : Rel S := fun a b => r b a

theorem exec_reverse {S : Type} (rs : List (Rel S)) (a b : S) :
    Exec (rs.reverse.map flipRel) b a ↔ Exec rs a b := by
  induction rs generalizing a b with
  | nil => simp [Exec,eq_comm]
  | cons r rs ih =>
    rw [List.reverse_cons,List.map_append,exec_append]
    change (∃ c, Exec (rs.reverse.map flipRel) b c ∧
      ∃ d, r d c ∧ d = a) ↔ ∃ c, r a c ∧ Exec rs c b
    constructor
    · rintro ⟨c,hc,d,hr,rfl⟩
      exact ⟨c,hr,(ih c b).mp hc⟩
    · rintro ⟨c,hr,hc⟩
      exact ⟨c,(ih c b).mpr hc,a,hr,rfl⟩

def run {S : Type} : List (S → S) → S → S
  | [], a => a
  | f :: fs, a => run fs (f a)

def graph {S : Type} (f : S → S) : Rel S := fun a b => f a = b

theorem exec_forward {S : Type} (fs : List (S → S)) (a b : S) :
    Exec (fs.map graph) a b ↔ run fs a = b := by
  induction fs generalizing a with
  | nil => rfl
  | cons f fs ih =>
    change (∃ c, f a = c ∧ Exec (fs.map graph) c b) ↔ run fs (f a) = b
    constructor
    · rintro ⟨c,rfl,hc⟩
      exact (ih _).mp hc
    · intro h
      exact ⟨f a,rfl,(ih _).mpr h⟩

theorem reversed_segment_exact {S : Type} (fs : List (S → S)) (a b : S) :
    Exec ((fs.map graph).reverse.map flipRel) b a ↔ run fs a = b :=
  (exec_reverse (fs.map graph) a b).trans (exec_forward fs a b)

def localSteps {J S : Type} [DecidableEq J] (j : J) :
    List (J × Rel S) → List (Rel S)
  | [] => []
  | (i,r) :: es => if i = j then r :: localSteps j es else localSteps j es

def productStep {J S : Type} (e : J × Rel S) : Rel (J → S) :=
  fun a b => e.2 (a e.1) (b e.1) ∧ ∀ j, j ≠ e.1 → b j = a j

/-- Arbitrary interleaving of independent segment steps is equivalent
to the local reachability constraints, preserving each local order. -/
theorem interleaving_iff {J S : Type} [DecidableEq J]
    (es : List (J × Rel S)) (a b : J → S) :
    Exec (es.map productStep) a b ↔ ∀ j, Exec (localSteps j es) (a j) (b j) := by
  induction es generalizing a with
  | nil =>
    change a = b ↔ ∀ j, a j = b j
    exact ⟨fun h j => congrFun h j,fun h => funext h⟩
  | cons e es ih =>
    rcases e with ⟨i,r⟩
    change (∃ c, (r (a i) (c i) ∧ ∀ j, j ≠ i → c j = a j) ∧
      Exec (es.map productStep) c b) ↔
      ∀ j, Exec (localSteps j ((i,r) :: es)) (a j) (b j)
    constructor
    · rintro ⟨c,⟨hr,he⟩,hc⟩ j
      have ht := (ih c).mp hc j
      by_cases hj : i = j
      · subst j
        simpa [localSteps,Exec] using
          (show ∃ z, r (a i) z ∧ Exec (localSteps i es) z (b i) from ⟨c i,hr,ht⟩)
      · rw [localSteps,if_neg hj]
        rwa [he j (Ne.symm hj)] at ht
    · intro h
      have hi := h i
      simp only [localSteps,if_pos rfl,Exec] at hi
      obtain ⟨v,hv,ht⟩ := hi
      let c : J → S := fun j => if j = i then v else a j
      refine ⟨c,⟨?_,?_⟩,(ih c).mpr ?_⟩
      · simpa [c] using hv
      · intro j hj
        simp [c,hj]
      · intro j
        by_cases hj : j = i
        · subst j
          simpa [c] using ht
        · have hh := h j
          rw [localSteps,if_neg (Ne.symm hj)] at hh
          simpa [c,hj] using hh

def boundaryHistory {S : Type} : List (List (S → S)) → S → List S
  | [], a => [a]
  | fs :: fss, a => a :: boundaryHistory fss (run fs a)

def Boundary {S : Type} : List (List (S → S)) → S → List S → Prop
  | [], a, h => h = [a]
  | fs :: fss, a, h =>
      ∃ c tail, h = a :: tail ∧ Exec (fs.map graph) a c ∧ Boundary fss c tail

theorem boundary_unique {S : Type} (fss : List (List (S → S))) (a : S) (h : List S) :
    Boundary fss a h ↔ h = boundaryHistory fss a := by
  induction fss generalizing a h with
  | nil => rfl
  | cons fs fss ih =>
    constructor
    · rintro ⟨c,tail,he,hc,ht⟩
      have hc' := (exec_forward fs a c).mp hc
      subst c
      rw [(ih _ _).mp ht] at he
      exact he
    · intro he
      subst h
      exact ⟨run fs a,boundaryHistory fss (run fs a),rfl,
        (exec_forward fs a _).mpr rfl,(ih _ _).mpr rfl⟩

end RiemannR220

#print axioms RiemannR220.exec_append
#print axioms RiemannR220.exec_reverse
#print axioms RiemannR220.exec_forward
#print axioms RiemannR220.reversed_segment_exact
#print axioms RiemannR220.interleaving_iff
#print axioms RiemannR220.boundary_unique
