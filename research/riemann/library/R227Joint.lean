import R227

/-! R227Joint: sum the aligned term recurrences. The alignment and
assignment enumeration hypotheses are explicit, not hidden axioms. -/
namespace RiemannR227Joint
open RiemannR225 (Term terms contribution total weighted_partition)
open RiemannR227 (Layer rules neutral dp bitLists pathWeight inputBits inputWeight
  evalScan runB aligned_contribution dp_eq_bits path_assignment)

theorem sum_add {A : Type} (xs : List A) (f g : A → Nat) :
    total (xs.map (fun x => f x+g x)) =
      total (xs.map f)+total (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total,ih]; omega

theorem sum_swap {A B : Type} (xs : List A) (ys : List B) (f : A → B → Nat) :
    total (xs.map (fun x => total (ys.map (f x)))) =
      total (ys.map (fun y => total (xs.map (fun x => f x y)))) := by
  induction xs with
  | nil => simp [total,RiemannR227.total_zero]
  | cons x xs ih =>
    simp only [List.map_cons,total]
    rw [ih,← sum_add ys]

theorem term_sum {I S : Type} (T : Term I) (ls : List (Layer I S))
    (pad : List I) (h : (rules ls).Perm (T.rules ++ pad.map neutral))
    (xs : List (I → Bool))
    (hbits : xs.map (fun x => inputBits x ls) = bitLists ls.length)
    (s : S) (a : Bool → Bool) (b : S → Bool) :
    dp a b ls (s,T.base) =
      total (xs.map (fun x =>
        contribution x a (if b (runB x ls s) then inputWeight x ls else 0) T)) := by
  rw [dp_eq_bits,← hbits,List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  change pathWeight a b ls (s,T.base) (inputBits x ls) = _
  rw [path_assignment,aligned_contribution x T ls pad h]

/-- Joint weighted count, with explicit alignment of every compiled term
to B and a shared enumeration of assignments in B's order. -/
theorem r69_joint_weighted {I S : Type} (A : List (RiemannR225.Layer I))
    (start : Bool) (s : S) (a : Bool → Bool) (b : S → Bool)
    (xs : List (I → Bool)) (align : Term I → List (Layer I S))
    (pad : Term I → List I) (B : (I → Bool) → S)
    (W : (I → Bool) → Nat)
    (ha : ∀ T ∈ terms A start, (rules (align T)).Perm (T.rules ++ (pad T).map neutral))
    (he : ∀ T ∈ terms A start, xs.map (fun x => inputBits x (align T)) =
      bitLists (align T).length)
    (hb : ∀ T ∈ terms A start, ∀ x, runB x (align T) s = B x)
    (hw : ∀ T ∈ terms A start, ∀ x, inputWeight x (align T) = W x) :
    total ((terms A start).map (fun T => dp a b (align T) (s,T.base))) =
      total (xs.map (fun x => if a (RiemannR225.run x A start) && b (B x) then W x else 0)) := by
  have h : total ((terms A start).map (fun T => dp a b (align T) (s,T.base))) =
      total ((terms A start).map (fun T => total (xs.map (fun x =>
        contribution x a (if b (B x) then W x else 0) T)))) := by
    congr 1
    apply List.map_congr_left
    intro T hT
    rw [term_sum T (align T) (pad T) (ha T hT) xs (he T hT) s a b]
    congr 1
    apply List.map_congr_left
    intro x _
    rw [hb T hT x,hw T hT x]
  rw [h,sum_swap]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [weighted_partition]
  cases h1 : a (RiemannR225.run x A start) <;> cases h2 : b (B x) <;> simp [h1,h2]

end RiemannR227Joint

#print axioms RiemannR227Joint.sum_swap
#print axioms RiemannR227Joint.term_sum
#print axioms RiemannR227Joint.r69_joint_weighted
