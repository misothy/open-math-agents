import Std

/-! R225: original R69 mixed-width compilation. A term has a constant
initial bit and a list of unary masks and parity contributions.
The active terms form a singleton on every complete assignment. -/
namespace RiemannR225

abbrev Layer (I : Type) := I × (Bool → Bool → Bool)

structure Rule (I : Type) where
  var : I
  allow : Bool → Bool
  flip : Bool → Bool

structure Term (I : Type) where
  base : Bool
  rules : List (Rule I)

def evaluateRules {I : Type} (x : I → Bool) :
    List (Rule I) → Option Bool
  | [] => some false
  | r :: rs =>
    if r.allow (x r.var) then
      (evaluateRules x rs).map (fun b => Bool.xor b (r.flip (x r.var)))
    else none

def eval {I : Type} (x : I → Bool) (T : Term I) : Option Bool :=
  (evaluateRules x T.rules).map (fun b => Bool.xor T.base b)

def reset (f : Bool → Bool) : Bool := f false == f true

def permRule {I : Type} (l : Layer I) : Rule I :=
  ⟨l.1,fun v => !reset (l.2 v),fun v => l.2 v false⟩

def resetTerm {I : Type} (l : Layer I) (b : Bool) : Term I :=
  ⟨l.2 b false,[⟨l.1,fun v => (v == b) && reset (l.2 v),fun _ => false⟩]⟩

def advance {I : Type} (l : Layer I) (T : Term I) : Term I :=
  ⟨T.base,permRule l :: T.rules⟩

def step {I : Type} (l : Layer I) (ts : List (Term I)) : List (Term I) :=
  ts.map (advance l) ++ [resetTerm l false,resetTerm l true]

def compile {I : Type} : List (Layer I) → List (Term I) → List (Term I)
  | [], ts => ts
  | l :: ls, ts => compile ls (step l ts)

def run {I : Type} (x : I → Bool) : List (Layer I) → Bool → Bool
  | [], b => b
  | l :: ls, b => run x ls (l.2 (x l.1) b)

def active {I : Type} (x : I → Bool) (ts : List (Term I)) : List Bool :=
  ts.filterMap (eval x)

theorem advance_eval {I : Type} (x : I → Bool) (l : Layer I) (T : Term I) :
    eval x (advance l T) =
      if reset (l.2 (x l.1)) then none
      else (eval x T).map (l.2 (x l.1)) := by
  rcases l with ⟨i,f⟩
  rcases T with ⟨b,rs⟩
  cases h0 : f (x i) false <;> cases h1 : f (x i) true <;>
    cases b <;> cases hr : evaluateRules x rs with
    | none => simp [eval,advance,permRule,evaluateRules,reset,h0,h1,hr]
    | some a =>
      cases a <;> simp [eval,advance,permRule,evaluateRules,reset,h0,h1,hr]

theorem reset_eval {I : Type} (x : I → Bool) (l : Layer I) (b : Bool) :
    eval x (resetTerm l b) =
      if x l.1 = b ∧ reset (l.2 (x l.1)) = true
      then some (l.2 (x l.1) false) else none := by
  rcases l with ⟨i,f⟩
  cases hx : x i <;> cases b <;>
    simp [eval,resetTerm,evaluateRules,hx]

theorem active_advance {I : Type} (x : I → Bool) (l : Layer I)
    (ts : List (Term I)) :
    active x (ts.map (advance l)) =
      if reset (l.2 (x l.1)) then [] else (active x ts).map (l.2 (x l.1)) := by
  induction ts with
  | nil => cases h : reset (l.2 (x l.1)) <;> simp [active,h]
  | cons T ts ih =>
    unfold active at *
    simp only [List.map_cons,List.filterMap_cons,advance_eval,ih]
    cases h : reset (l.2 (x l.1)) <;>
      cases he : eval x T <;> simp [h,he]

theorem step_active {I : Type} (x : I → Bool) (l : Layer I)
    (ts : List (Term I)) (b : Bool) (h : active x ts = [b]) :
    active x (step l ts) = [l.2 (x l.1) b] := by
  unfold step
  change active x (ts.map (advance l) ++ [resetTerm l false,resetTerm l true]) = _
  have he : active x (ts.map (advance l) ++ [resetTerm l false,resetTerm l true]) =
      active x (ts.map (advance l)) ++ active x [resetTerm l false,resetTerm l true] := by
    simp [active,List.filterMap_append]
  rw [he,active_advance,h]
  rcases l with ⟨i,f⟩
  cases hx : x i <;> cases h0 : f (x i) false <;>
    cases h1 : f (x i) true <;> cases b <;>
    simp_all [active,reset_eval,reset]

theorem compile_active {I : Type} (x : I → Bool) (ls : List (Layer I))
    (ts : List (Term I)) (b : Bool) (h : active x ts = [b]) :
    active x (compile ls ts) = [run x ls b] := by
  induction ls generalizing ts b with
  | nil => exact h
  | cons l ls ih =>
    exact ih (step l ts) (l.2 (x l.1) b) (step_active x l ts b h)

theorem compile_length {I : Type} (ls : List (Layer I)) (ts : List (Term I)) :
    (compile ls ts).length = ts.length + 2*ls.length := by
  induction ls generalizing ts with
  | nil => simp [compile]
  | cons l ls ih =>
    simp [compile,ih,step]
    omega

def terms {I : Type} (ls : List (Layer I)) (b : Bool) : List (Term I) :=
  compile ls [⟨b,[]⟩]

theorem terms_exact {I : Type} (x : I → Bool) (ls : List (Layer I)) (b : Bool) :
    active x (terms ls b) = [run x ls b] := by
  apply compile_active
  cases b <;> rfl

theorem terms_length {I : Type} (ls : List (Layer I)) (b : Bool) :
    (terms ls b).length = 1+2*ls.length := by
  exact compile_length ls [⟨b,[]⟩]

def total : List Nat → Nat
  | [] => 0
  | a :: as => a + total as

def contribution {I : Type} (x : I → Bool) (accept : Bool → Bool)
    (w : Nat) (T : Term I) : Nat :=
  match eval x T with
  | none => 0
  | some b => if accept b then w else 0

theorem sum_active {I : Type} (x : I → Bool) (accept : Bool → Bool)
    (w : Nat) (ts : List (Term I)) :
    total (ts.map (contribution x accept w)) =
      total ((active x ts).map (fun b => if accept b then w else 0)) := by
  induction ts with
  | nil => rfl
  | cons T ts ih =>
    unfold active at *
    simp only [List.map_cons,total,List.filterMap_cons,contribution]
    cases he : eval x T <;> simp [he,total,ih]

/-- Every input has exactly its original weighted contribution across all
compiled terms; even zero weights and rejecting states are allowed. -/
theorem weighted_partition {I : Type} (x : I → Bool) (ls : List (Layer I))
    (b : Bool) (accept : Bool → Bool) (w : Nat) :
    total ((terms ls b).map (contribution x accept w)) =
      if accept (run x ls b) then w else 0 := by
  rw [sum_active,terms_exact]
  simp [total]

end RiemannR225

#print axioms RiemannR225.advance_eval
#print axioms RiemannR225.reset_eval
#print axioms RiemannR225.step_active
#print axioms RiemannR225.terms_exact
#print axioms RiemannR225.terms_length
#print axioms RiemannR225.weighted_partition
