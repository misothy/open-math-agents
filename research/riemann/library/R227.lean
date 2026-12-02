import R225

/-! R227: weighted mixed-width product-state recurrence.
An aligned term has one rule per B layer; unused variables are padded
with neutral rules. Permutation of these rules does not change semantics. -/
namespace RiemannR227
open RiemannR225 (Rule Term evaluateRules eval terms contribution total)

theorem rules_perm {I : Type} (x : I → Bool) {rs ts : List (Rule I)}
    (h : rs.Perm ts) : evaluateRules x rs = evaluateRules x ts := by
  induction h with
  | nil => rfl
  | cons r _ ih => simp [evaluateRules,ih]
  | swap r s rs =>
    cases h1 : r.allow (x r.var) <;> cases h2 : s.allow (x s.var) <;>
      cases h3 : r.flip (x r.var) <;> cases h4 : s.flip (x s.var) <;>
      cases h5 : evaluateRules x rs with
      | none => simp [evaluateRules,h1,h2,h3,h4,h5]
      | some b => cases b <;> simp [evaluateRules,h1,h2,h3,h4,h5]
  | trans _ _ h1 h2 => exact h1.trans h2

def neutral {I : Type} (i : I) : Rule I :=
  ⟨i,fun _ => true,fun _ => false⟩

theorem neutral_append {I : Type} (x : I → Bool) (rs : List (Rule I))
    (is : List I) :
    evaluateRules x (rs ++ is.map neutral) = evaluateRules x rs := by
  induction rs with
  | nil =>
    induction is with
    | nil => rfl
    | cons i is ih =>
      change evaluateRules x (is.map neutral) = some false at ih
      simp [evaluateRules,neutral,ih]
  | cons r rs ih => simp [evaluateRules,ih]

structure Layer (I S : Type) where
  rule : Rule I
  next : Bool → S → S
  weight : Bool → Nat

def rules {I S : Type} (ls : List (Layer I S)) := ls.map Layer.rule

def step {I S : Type} (l : Layer I S) (v : Bool) (s : S × Bool) : Option (S × Bool) :=
  if l.rule.allow v then some (l.next v s.1, Bool.xor s.2 (l.rule.flip v)) else none

def scan {I S : Type} (x : I → Bool) :
    List (Layer I S) → S × Bool → Option (S × Bool)
  | [], s => some s
  | l::ls, s => (step l (x l.rule.var) s).bind (scan x ls)

def runB {I S : Type} (x : I → Bool) : List (Layer I S) → S → S
  | [], s => s
  | l::ls, s => runB x ls (l.next (x l.rule.var) s)

theorem scan_exact {I S : Type} (x : I → Bool) (ls : List (Layer I S))
    (s : S) (p : Bool) :
    scan x ls (s,p) =
      (evaluateRules x (rules ls)).map (fun b => (runB x ls s,Bool.xor p b)) := by
  induction ls generalizing s p with
  | nil => cases p <;> rfl
  | cons l ls ih =>
    cases ha : l.rule.allow (x l.rule.var)
    · simp [scan,step,rules,evaluateRules,ha]
    · simp only [scan,step,ha,if_true,Option.bind_some,ih,rules,List.map_cons,
        evaluateRules,runB]
      cases hf : l.rule.flip (x l.rule.var) <;> cases p <;>
        cases he : evaluateRules x (List.map Layer.rule ls) with
        | none => simp [hf,he,ih,rules]
        | some b => cases b <;> simp [hf,he,ih,rules]

/-- The scan of a padded/reordered term realizes its original evaluation. -/
theorem aligned_scan {I S : Type} (x : I → Bool) (T : Term I)
    (ls : List (Layer I S)) (pad : List I)
    (h : (rules ls).Perm (T.rules ++ pad.map neutral)) (s : S) :
    scan x ls (s,T.base) =
      (eval x T).map (fun p => (runB x ls s,p)) := by
  rw [scan_exact,rules_perm x h,neutral_append]
  unfold eval
  cases he : evaluateRules x T.rules <;> rfl

def terminal {S : Type} (a : Bool → Bool) (b : S → Bool) (s : S × Bool) : Nat :=
  if a s.2 && b s.1 then 1 else 0

def evalScan {I S : Type} (a : Bool → Bool) (b : S → Bool)
    (x : I → Bool) (ls : List (Layer I S)) (s : S × Bool) : Nat :=
  match scan x ls s with
  | none => 0
  | some z => terminal a b z

theorem aligned_contribution {I S : Type} (x : I → Bool) (T : Term I)
    (ls : List (Layer I S)) (pad : List I)
    (h : (rules ls).Perm (T.rules ++ pad.map neutral))
    (s : S) (a : Bool → Bool) (b : S → Bool) (w : Nat) :
    w * evalScan a b x ls (s,T.base) =
      contribution x a (if b (runB x ls s) then w else 0) T := by
  unfold evalScan
  rw [aligned_scan x T ls pad h s]
  cases he : eval x T with
  | none => simp [contribution,he]
  | some p =>
    cases ha : a p <;> cases hb : b (runB x ls s) <;>
      simp [contribution,terminal,he,ha,hb]

def dp {I S : Type} (a : Bool → Bool) (b : S → Bool) :
    List (Layer I S) → S × Bool → Nat
  | [], s => terminal a b s
  | l::ls, s =>
    let v := fun bit => match step l bit s with
      | none => 0
      | some z => l.weight bit * dp a b ls z
    v false + v true

def bitLists : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (bitLists n).map (List.cons false) ++ (bitLists n).map (List.cons true)

def pathWeight {I S : Type} (a : Bool → Bool) (b : S → Bool) :
    List (Layer I S) → S × Bool → List Bool → Nat
  | [], s, [] => terminal a b s
  | l::ls, s, v::vs =>
    match step l v s with
    | none => 0
    | some z => l.weight v * pathWeight a b ls z vs
  | _,_,_ => 0

theorem total_append (xs ys : List Nat) :
    total (xs++ys) = total xs+total ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih,Nat.add_assoc]

theorem total_scale {A : Type} (xs : List A) (f : A → Nat) (k : Nat) :
    total (xs.map (fun x => k*f x)) = k * total (xs.map f) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih,Nat.mul_add]

theorem total_zero {A : Type} (xs : List A) :
    total (xs.map (fun _ => 0)) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total,ih]

theorem dp_eq_bits {I S : Type} (a : Bool → Bool) (b : S → Bool)
    (ls : List (Layer I S)) (s : S × Bool) :
    dp a b ls s = total ((bitLists ls.length).map (pathWeight a b ls s)) := by
  induction ls generalizing s with
  | nil => simp [dp,bitLists,pathWeight,total]
  | cons l ls ih =>
    simp only [dp,List.length_cons,bitLists,List.map_append,total_append,List.map_map]
    have h : ∀ v : Bool,
        (match step l v s with
         | none => 0
         | some z => l.weight v * dp a b ls z) =
        total ((bitLists ls.length).map (fun vs => pathWeight a b (l::ls) s (v::vs))) := by
      intro v
      cases he : step l v s with
      | none => simp [pathWeight,he,total_zero]
      | some z => simp [pathWeight,he,total_scale,ih]
    rw [h false,h true]
    rfl

def inputBits {I S : Type} (x : I → Bool) (ls : List (Layer I S)) :=
  ls.map (fun l => x l.rule.var)

def inputWeight {I S : Type} (x : I → Bool) : List (Layer I S) → Nat
  | [] => 1
  | l::ls => l.weight (x l.rule.var) * inputWeight x ls

theorem path_assignment {I S : Type} (a : Bool → Bool) (b : S → Bool)
    (x : I → Bool) (ls : List (Layer I S)) (s : S × Bool) :
    pathWeight a b ls s (inputBits x ls) =
      inputWeight x ls * evalScan a b x ls s := by
  induction ls generalizing s with
  | nil => simp [inputBits,inputWeight,pathWeight,evalScan,scan]
  | cons l ls ih =>
    cases he : step l (x l.rule.var) s with
    | none => simp [inputBits,pathWeight,he,inputWeight,evalScan,scan]
    | some z =>
      simp only [inputBits,List.map_cons,pathWeight,he,inputWeight,evalScan,scan,Option.bind_some]
      have h := ih z
      unfold inputBits evalScan at h
      rw [h,Nat.mul_assoc]
      rfl

/-- Finite product state and two bit choices per layer. For a table on
d original states, 2*d entries each with two branch contributions.
This counts the update slots, not the runtime of the recursive dp. -/
theorem update_slots (m d : Nat) : (m*(2*d))*2 = 4*m*d := by
  calc
    _ = (2*2)*m*d := by ac_rfl
    _ = _ := rfl

end RiemannR227

#print axioms RiemannR227.rules_perm
#print axioms RiemannR227.neutral_append
#print axioms RiemannR227.scan_exact
#print axioms RiemannR227.aligned_scan
#print axioms RiemannR227.aligned_contribution
#print axioms RiemannR227.dp_eq_bits
#print axioms RiemannR227.path_assignment
