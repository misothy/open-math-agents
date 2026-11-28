import Std

/-! R226: actual three-state transitions for the original R68
occurrence-copy CNF reduction. The order construction is explicit;
read-once and complexity transfer are separate written obligations. -/
namespace RiemannR226

inductive State where
  | live : Bool → State
  | dead : State
  deriving DecidableEq

abbrev Layer (V : Type) := V × (Bool → State → State)
abbrev Lit (O : Type) := O × Bool

def run {V : Type} (x : V → Bool) : List (Layer V) → State → State
  | [], s => s
  | l::ls, s => run x ls (l.2 (x l.1) s)

theorem run_append {V : Type} (x : V → Bool) (a b : List (Layer V)) (s : State) :
    run x (a++b) s = run x b (run x a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons l ls ih => exact ih _

def update (sign last v : Bool) : State → State
  | .dead => .dead
  | .live b =>
    let hit := b || (v == sign)
    if last then (if hit then .live false else .dead) else .live hit

def clauseCode {I O : Type} : List (Lit O) → List (Layer (Sum I O))
  | [] => []
  | l::ls => (Sum.inr l.1,update l.2 ls.isEmpty) :: clauseCode ls

def clauseSat {I O : Type} (x : Sum I O → Bool) (ls : List (Lit O)) : Bool :=
  ls.any (fun l => x (Sum.inr l.1) == l.2)

theorem run_clause {I O : Type} (x : Sum I O → Bool) (ls : List (Lit O))
    (h : ls ≠ []) (s : State) :
    run x (clauseCode ls) s =
      match s with
      | .dead => .dead
      | .live b => if b || clauseSat x ls then .live false else .dead := by
  induction ls generalizing s with
  | nil => exact False.elim (h rfl)
  | cons l ls ih =>
    cases ls with
    | nil =>
      cases s <;> simp [clauseCode,run,update,clauseSat]
    | cons l' ls' =>
      have ht : l'::ls' ≠ [] := by simp
      change run x (clauseCode (l'::ls')) (update l.2 false (x (Sum.inr l.1)) s) = _
      rw [ih ht]
      cases s with
      | dead => rfl
      | live b =>
        change (if (b || (x (Sum.inr l.1) == l.2)) || clauseSat x (l'::ls') then State.live false else State.dead) =
          (if b || ((x (Sum.inr l.1) == l.2) || clauseSat x (l'::ls')) then State.live false else State.dead)
        cases b <;> rfl

def formulaCode {I O : Type} (F : List (List (Lit O))) :
    List (Layer (Sum I O)) := F.flatMap clauseCode

def formulaSat {I O : Type} (x : Sum I O → Bool) (F : List (List (Lit O))) : Bool :=
  F.all (clauseSat x)

theorem run_formula {I O : Type} (x : Sum I O → Bool) (F : List (List (Lit O)))
    (h : ∀ c ∈ F, c ≠ []) (s : State) :
    run x (formulaCode F) s =
      match s with
      | .live false => if formulaSat x F then .live false else .dead
      | .dead => .dead
      | .live true =>
        match F with
        | [] => .live true
        | _::fs => if formulaSat x fs then .live false else .dead := by
  induction F generalizing s with
  | nil => cases s with
           | dead => rfl
           | live b => cases b <;> rfl
  | cons c cs ih =>
    have hc := h c (by simp)
    have ht : ∀ d ∈ cs, d ≠ [] := fun d hd => h d (by simp [hd])
    change run x (clauseCode c ++ formulaCode cs) s = _
    rw [run_append,run_clause x c hc]
    cases s with
    | dead => exact ih ht .dead
    | live b =>
      cases b
      · change run x (formulaCode cs) (if clauseSat x c then .live false else .dead) =
          (if clauseSat x c && formulaSat x cs then .live false else .dead)
        cases he : clauseSat x c
        · simp only [Bool.false_eq_true,if_false,Bool.false_and]
          exact ih ht .dead
        · simp only [if_true,Bool.true_and]
          exact ih ht (.live false)
      · exact ih ht (.live false)

def ignore {I O : Type} (i : I) : Layer (Sum I O) :=
  (Sum.inl i,fun _ s => s)

theorem run_ignore {I O : Type} (x : Sum I O → Bool) (is : List I) (s : State) :
    run x (is.map ignore) s = s := by
  induction is with
  | nil => rfl
  | cons i is ih => exact ih

def codeA {I O : Type} (is : List I) (F : List (List (Lit O))) :
    List (Layer (Sum I O)) := is.map ignore ++ formulaCode F

def acceptA (s : State) : Bool := s == .live false

theorem A_correct {I O : Type} (x : Sum I O → Bool) (is : List I)
    (F : List (List (Lit O))) (h : ∀ c ∈ F, c ≠ []) :
    acceptA (run x (codeA is F) (.live false)) = formulaSat x F := by
  unfold codeA
  rw [run_append,run_ignore,run_formula x F h]
  change acceptA (if formulaSat x F then .live false else .dead) = formulaSat x F
  cases he : formulaSat x F <;> rfl

def load (v : Bool) : State → State
  | .dead => .dead
  | .live _ => .live v

def compare (v : Bool) : State → State
  | .dead => .dead
  | .live b => if b = v then .live b else .dead

def groupCode {I O : Type} (i : I) (os : List O) : List (Layer (Sum I O)) :=
  (Sum.inl i,load) :: os.map (fun o => (Sum.inr o,compare))

def groupSat {I O : Type} (x : Sum I O → Bool) (i : I) (os : List O) : Bool :=
  os.all (fun o => x (Sum.inr o) == x (Sum.inl i))

theorem run_compare {I O : Type} (x : Sum I O → Bool) (os : List O) (s : State) :
    run x (os.map (fun o => (Sum.inr o,compare))) s =
      match s with
      | .dead => .dead
      | .live b => if os.all (fun o => x (Sum.inr o) == b) then .live b else .dead := by
  induction os generalizing s with
  | nil => cases s <;> rfl
  | cons o os ih =>
    change run x (os.map (fun o => (Sum.inr o,compare))) (compare (x (Sum.inr o)) s) = _
    cases s with
    | dead => exact ih .dead
    | live b =>
      by_cases he : x (Sum.inr o) = b
      · simp [compare,he,ih]
      · have hn : b ≠ x (Sum.inr o) := Ne.symm he
        simp [compare,hn,he,ih]

theorem run_group {I O : Type} (x : Sum I O → Bool) (i : I) (os : List O) (s : State) :
    run x (groupCode i os) s =
      match s with
      | .dead => .dead
      | .live _ => if groupSat x i os then .live (x (.inl i)) else .dead := by
  change run x (os.map (fun o => (Sum.inr o,compare))) (load (x (.inl i)) s) = _
  rw [run_compare]
  cases s <;> rfl

def acceptB : State → Bool
  | .dead => false
  | .live _ => true

def codeB {I O : Type} [DecidableEq I] (is : List I) (os : List O) (owner : O → I) :
    List (Layer (Sum I O)) :=
  is.flatMap (fun i => groupCode i (os.filter (fun o => decide (owner o = i))))

theorem B_dead {I O : Type} [DecidableEq I] (x : Sum I O → Bool)
    (is : List I) (os : List O) (owner : O → I) :
    run x (codeB is os owner) .dead = .dead := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    change run x (groupCode i _ ++ codeB is os owner) .dead = _
    rw [run_append,run_group,ih]

theorem B_correct {I O : Type} [DecidableEq I] (x : Sum I O → Bool)
    (is : List I) (os : List O) (owner : O → I) (b : Bool) :
    acceptB (run x (codeB is os owner) (.live b)) =
      is.all (fun i => groupSat x i (os.filter (fun o => decide (owner o = i)))) := by
  induction is generalizing b with
  | nil => rfl
  | cons i is ih =>
    change acceptB (run x (groupCode i _ ++ codeB is os owner) (.live b)) = _
    rw [run_append,run_group]
    change acceptB (run x (codeB is os owner)
      (if groupSat x i (os.filter (fun o => decide (owner o = i))) then .live (x (.inl i)) else .dead)) =
      (groupSat x i (os.filter (fun o => decide (owner o = i))) &&
        is.all (fun i => groupSat x i (os.filter (fun o => decide (owner o = i)))))
    cases he : groupSat x i (os.filter (fun o => decide (owner o = i)))
    · simp only [Bool.false_eq_true,if_false,Bool.false_and]
      rw [B_dead]
      rfl
    · simp only [if_true,Bool.true_and]
      exact ih _

def extend {I O : Type} (owner : O → I) (v : I → Bool) : Sum I O → Bool
  | .inl i => v i
  | .inr o => v (owner o)

theorem B_consistent {I O : Type} [DecidableEq I] (x : Sum I O → Bool)
    (is : List I) (os : List O) (owner : O → I)
    (hi : ∀ i, i ∈ is) (ho : ∀ o, o ∈ os) :
    acceptB (run x (codeB is os owner) (.live false)) = true ↔
      x = extend owner (fun i => x (.inl i)) := by
  rw [B_correct]
  constructor
  · intro h
    funext a
    cases a with
    | inl i => rfl
    | inr o =>
      have hg := List.all_eq_true.mp h (owner o) (hi _)
      have hm : o ∈ os.filter (fun p => decide (owner p = owner o)) := by
        simp [ho o]
      have he := List.all_eq_true.mp hg o hm
      simpa [extend] using he
  · intro h
    apply List.all_eq_true.mpr
    intro i _
    apply List.all_eq_true.mpr
    intro o ho'
    have he := (List.mem_filter.mp ho').2
    have hh := congrFun h (.inr o)
    simp [extend] at hh
    simp at he
    simp [hh,he]

def originalSat {I O : Type} (owner : O → I) (v : I → Bool)
    (F : List (List (Lit O))) : Bool :=
  F.all (fun c => c.any (fun l => v (owner l.1) == l.2))

theorem original_sat {I O : Type} (owner : O → I) (v : I → Bool)
    (F : List (List (Lit O))) :
    formulaSat (extend owner v) F = originalSat owner v F := rfl

/-- B has exactly one extension for each original assignment; A
accepts precisely when that original assignment satisfies the CNF. -/
theorem r68_parsimonious {I O : Type} [DecidableEq I]
    (is : List I) (os : List O) (owner : O → I)
    (hi : ∀ i, i ∈ is) (ho : ∀ o, o ∈ os)
    (F : List (List (Lit O))) (hf : ∀ c ∈ F, c ≠ [])
    (x : Sum I O → Bool) :
    (acceptA (run x (codeA is F) (.live false)) = true ∧
     acceptB (run x (codeB is os owner) (.live false)) = true) ↔
    (x = extend owner (fun i => x (.inl i)) ∧
      originalSat owner (fun i => x (.inl i)) F = true) := by
  rw [A_correct x is F hf,B_consistent x is os owner hi ho]
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨hb,?_⟩
    rw [hb] at ha
    exact ha
  · rintro ⟨hb,ha⟩
    refine ⟨?_,hb⟩
    conv => lhs; rw [hb]
    exact ha

end RiemannR226

#print axioms RiemannR226.run_clause
#print axioms RiemannR226.run_formula
#print axioms RiemannR226.A_correct
#print axioms RiemannR226.run_group
#print axioms RiemannR226.B_consistent
#print axioms RiemannR226.r68_parsimonious
