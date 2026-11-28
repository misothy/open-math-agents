import R225

namespace RiemannR239
open RiemannR225 (Layer Rule Term reset eval evaluateRules advance active active_advance run total contribution sum_active)

def groupedReset {I : Type} (l : Layer I) : Term I :=
  ⟨false,[⟨l.1,fun v => reset (l.2 v),fun v => l.2 v false⟩]⟩

theorem grouped_reset_eval {I : Type} (x : I → Bool) (l : Layer I) :
    eval x (groupedReset l) =
      if reset (l.2 (x l.1)) then some (l.2 (x l.1) false) else none := by
  rcases l with ⟨i,f⟩
  cases h0 : f (x i) false <;> cases h1 : f (x i) true <;>
    simp [groupedReset,eval,evaluateRules,reset,h0,h1]

def groupStep {I : Type} (l : Layer I) (ts : List (Term I)) : List (Term I) :=
  ts.map (advance l) ++ [groupedReset l]

theorem group_step_active {I : Type} (x : I → Bool) (l : Layer I)
    (ts : List (Term I)) (b : Bool) (h : active x ts = [b]) :
    active x (groupStep l ts) = [l.2 (x l.1) b] := by
  have he : active x (groupStep l ts) =
      active x (ts.map (advance l)) ++ active x [groupedReset l] := by
    simp [groupStep,active,List.filterMap_append]
  rw [he,active_advance,h]
  rcases l with ⟨i,f⟩
  cases h0 : f (x i) false <;> cases h1 : f (x i) true <;> cases b <;>
    simp [active,grouped_reset_eval,reset,h0,h1]

def groupCompile {I : Type} : List (Layer I) → List (Term I) → List (Term I)
  | [], ts => ts
  | l::ls, ts => groupCompile ls (groupStep l ts)

def groupTerms {I : Type} (ls : List (Layer I)) (b : Bool) : List (Term I) :=
  groupCompile ls [⟨b,[]⟩]

theorem group_compile_active {I : Type} (x : I → Bool) (ls : List (Layer I))
    (ts : List (Term I)) (b : Bool) (h : active x ts = [b]) :
    active x (groupCompile ls ts) = [run x ls b] := by
  induction ls generalizing ts b with
  | nil => exact h
  | cons l ls ih =>
    exact ih (groupStep l ts) (l.2 (x l.1) b) (group_step_active x l ts b h)

theorem group_compile_length {I : Type} (ls : List (Layer I)) (ts : List (Term I)) :
    (groupCompile ls ts).length = ts.length + ls.length := by
  induction ls generalizing ts with
  | nil => simp [groupCompile]
  | cons l ls ih =>
    simp [groupCompile,ih,groupStep]
    omega

theorem group_weighted {I : Type} (x : I → Bool) (ls : List (Layer I))
    (b : Bool) (accept : Bool → Bool) (w : Nat) :
    total ((groupTerms ls b).map (contribution x accept w)) =
      if accept (run x ls b) then w else 0 := by
  rw [sum_active]
  have h : active x (groupTerms ls b) = [run x ls b] := by
    apply group_compile_active
    cases b <;> rfl
  rw [h]
  simp [total]

/-- Cached ordered products: the stored aggregate is recomputed only
on the selected root-to-leaf path. No commutativity is required. -/
inductive Tree (K : Type) where
  | leaf : K → Tree K
  | node : K → Tree K → Tree K → Tree K

def root {K : Type} : Tree K → K
  | .leaf x => x
  | .node x _ _ => x

def Valid {K : Type} (mul : K → K → K) : Tree K → Prop
  | .leaf _ => True
  | .node x l r => x = mul (root l) (root r) ∧ Valid mul l ∧ Valid mul r

def leaves {K : Type} : Tree K → List K
  | .leaf x => [x]
  | .node _ l r => leaves l ++ leaves r

def fold {K : Type} (one : K) (mul : K → K → K) : List K → K
  | [] => one
  | x::xs => mul x (fold one mul xs)

theorem fold_append {K : Type} (one : K) (mul : K → K → K)
    (hl : ∀ x, mul one x = x)
    (ha : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (xs ys : List K) :
    fold one mul (xs++ys) = mul (fold one mul xs) (fold one mul ys) := by
  induction xs with
  | nil => simp [fold,hl]
  | cons x xs ih => simp [fold,ih,ha]

theorem cache_exact {K : Type} (one : K) (mul : K → K → K)
    (hl : ∀ x, mul one x = x) (hr : ∀ x, mul x one = x)
    (ha : ∀ x y z, mul (mul x y) z = mul x (mul y z))
    (t : Tree K) (h : Valid mul t) : root t = fold one mul (leaves t) := by
  induction t with
  | leaf x => simp [root,leaves,fold,hr]
  | node x l r ihl ihr =>
    obtain ⟨he,h1,h2⟩ := h
    change x = fold one mul (leaves l++leaves r)
    rw [fold_append one mul hl ha,← ihl h1,← ihr h2]
    exact he

def replace {K : Type} (mul : K → K → K) (v : K) :
    List Bool → Tree K → Tree K
  | [], .leaf _ => .leaf v
  | [], t => t
  | _::_, .leaf x => .leaf x
  | false::ps, .node _ l r =>
    let l' := replace mul v ps l
    .node (mul (root l') (root r)) l' r
  | true::ps, .node _ l r =>
    let r' := replace mul v ps r
    .node (mul (root l) (root r')) l r'

theorem replace_valid {K : Type} (mul : K → K → K) (v : K)
    (ps : List Bool) (t : Tree K) (h : Valid mul t) :
    Valid mul (replace mul v ps t) := by
  induction ps generalizing t with
  | nil => cases t <;> simpa [replace,Valid] using h
  | cons p ps ih =>
    cases t with
    | leaf x => cases p <;> simp [replace,Valid]
    | node x l r =>
      obtain ⟨_,hl,hr⟩ := h
      cases p
      · exact ⟨rfl,ih l hl,hr⟩
      · exact ⟨rfl,hl,ih r hr⟩

def replaceCost {K : Type} : List Bool → Tree K → Nat
  | [], _ => 0
  | _::_, .leaf _ => 0
  | false::ps, .node _ l _ => 1+replaceCost ps l
  | true::ps, .node _ _ r => 1+replaceCost ps r

theorem replace_cost {K : Type} (ps : List Bool) (t : Tree K) :
    replaceCost ps t ≤ ps.length := by
  induction ps generalizing t with
  | nil => simp [replaceCost]
  | cons p ps ih =>
    cases t with
    | leaf x => simp [replaceCost]
    | node x l r =>
      cases p
      · have h := ih l
        simp only [replaceCost,List.length_cons]
        omega
      · have h := ih r
        simp only [replaceCost,List.length_cons]
        omega

end RiemannR239

#print axioms RiemannR239.grouped_reset_eval
#print axioms RiemannR239.group_compile_active
#print axioms RiemannR239.group_compile_length
#print axioms RiemannR239.group_weighted
#print axioms RiemannR239.cache_exact
#print axioms RiemannR239.replace_valid
#print axioms RiemannR239.replace_cost
