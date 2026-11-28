import R230

/-! R230Probability: actual recursively shaped coefficient tensors.
Each group has k+1 coordinates, with the first distinguished as pivot.
The other coordinates are enumerated by an explicit list of functions.
A nonzero tensor can have its coordinates relabelled to put one
nonzero coefficient at the all-pivot position. -/
namespace RiemannR230Probability
open RiemannR230 (total flat_const_length flat_length affine probability_step)

def Tensor : List Nat → Type
  | [] => Fin 3
  | k::ks => Tensor ks × (Fin k → Tensor ks)

def Table : List Nat → Type
  | [] => Unit
  | k::ks => (Fin 3 × (Fin k → Fin 3)) × Table ks

def residue (n : Nat) : Fin 3 := ⟨n % 3, Nat.mod_lt n (by decide)⟩

def pivot : (shape : List Nat) → Tensor shape → Fin 3
  | [], c => c
  | _::ks, c => pivot ks c.1

def rest : (k : Nat) → (ks : List Nat) → (Fin k → Tensor ks) →
    (Fin k → Fin 3) → Table ks → Fin 3
  | k, ks, c, e, t =>
    residue (total ((List.finRange k).map (fun i => (e i).val *
      (eval ks (c i) t).val)))
where
  eval : (shape : List Nat) → Tensor shape → Table shape → Fin 3
    | [], c, _ => c
    | k::ks, c, w =>
      residue ((eval ks c.1 w.2).val * w.1.1.val +
        (residue (total ((List.finRange k).map (fun i => (w.1.2 i).val *
          (eval ks (c.2 i) w.2).val)))).val)

abbrev eval := rest.eval

def values : List (Fin 3) := [0,1,2]

def tables (extra : (k : Nat) → List (Fin k → Fin 3)) :
    (shape : List Nat) → List (Table shape)
  | [] => [()]
  | k::ks => (tables extra ks).flatMap (fun t =>
    (extra k).flatMap (fun e => values.map (fun v => ((v,e),t))))

def count {A : Type} (p : A → Bool) (xs : List A) : Nat :=
  total (xs.map (fun x => if p x then 1 else 0))

def nonzero {shape : List Nat} (c : Tensor shape) (t : Table shape) : Bool :=
  (eval shape c t).val != 0

def good (extra : (k : Nat) → List (Fin k → Fin 3))
    (shape : List Nat) (c : Tensor shape) : Nat :=
  count (nonzero c) (tables extra shape)

theorem sum_append (xs ys : List Nat) :
    total (xs++ys) = total xs+total ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih,Nat.add_assoc]

theorem sum_le {A : Type} (xs : List A) (f g : A → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    total (xs.map f) ≤ total (xs.map g) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,total]
    omega

theorem sum_scale {A : Type} (xs : List A) (f : A → Nat) (a : Nat) :
    total (xs.map (fun x => a*f x)) = a*total (xs.map f) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih,Nat.mul_add]

theorem sum_const {A : Type} (xs : List A) (a : Nat) :
    total (xs.map (fun _ => a)) = xs.length*a := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih,Nat.succ_mul,Nat.add_comm]

theorem count_flat {A B : Type} (p : B → Bool) (xs : List A) (f : A → List B) :
    count p (xs.flatMap f) = total (xs.map (fun x => count p (f x))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [count,List.flatMap_cons,total,sum_append,ih]

theorem count_map {A B : Type} (p : B → Bool) (xs : List A) (f : A → B) :
    count p (xs.map f) = count (fun x => p (f x)) xs := by
  simp [count,List.map_map,Function.comp_def]

theorem line_count (a b : Fin 3) (ha : a.val ≠ 0) :
    count (fun v : Fin 3 => affine a b v.val != 0) values = 2 := by
  have h1 : a.val = 1 ∨ a.val = 2 := by omega
  have h2 : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
  rcases h1 with h | h <;> rcases h2 with k | k | k <;>
    simp [count,values,total,affine,h,k]

theorem eval_line (k : Nat) (ks : List Nat) (c : Tensor (k::ks))
    (e : Fin k → Fin 3) (t : Table ks) (h : (eval ks c.1 t).val ≠ 0) :
    count (nonzero c) (values.map (fun v => ((v,e),t))) = 2 := by
  rw [count_map]
  change count (fun v : Fin 3 => affine (eval ks c.1 t)
      (residue (total ((List.finRange k).map (fun i => (e i).val *
        (eval ks (c.2 i) t).val)))) v.val != 0) values = 2
  exact line_count _ _ h

theorem tables_length (extra : (k : Nat) → List (Fin k → Fin 3))
    (k : Nat) (ks : List Nat) :
    (tables extra (k::ks)).length =
      (tables extra ks).length*3*(extra k).length := by
  change ((tables extra ks).flatMap (fun t =>
    (extra k).flatMap (fun e => values.map (fun v => ((v,e),t))))).length = _
  rw [flat_const_length _ _ ((extra k).length*3)]
  · ac_rfl
  · intro t _
    apply flat_const_length
    intro e _
    rfl

theorem good_step (extra : (k : Nat) → List (Fin k → Fin 3))
    (k : Nat) (ks : List Nat) (c : Tensor (k::ks)) :
    2*good extra ks c.1*(extra k).length ≤ good extra (k::ks) c := by
  unfold good
  change 2*count (nonzero c.1) (tables extra ks)*(extra k).length ≤
    count (nonzero c) ((tables extra ks).flatMap (fun t =>
      (extra k).flatMap (fun e => values.map (fun v => ((v,e),t)))))
  rw [count_flat]
  have h := sum_le (tables extra ks)
    (fun t => (2*(extra k).length)*(if nonzero c.1 t then 1 else 0))
    (fun t => count (nonzero c) ((extra k).flatMap (fun e => values.map (fun v => ((v,e),t)))))
    (by
      intro t _
      by_cases he : (eval ks c.1 t).val = 0
      · simp [nonzero,he]
      · have hh : count (nonzero c) ((extra k).flatMap (fun e => values.map (fun v => ((v,e),t)))) =
            (extra k).length*2 := by
          rw [count_flat]
          calc
            _ = total ((extra k).map (fun _ => 2)) := by
              congr 1
              apply List.map_congr_left
              intro e _
              exact eval_line k ks c e t he
            _ = _ := sum_const _ _
        rw [hh]
        simp [nonzero,he,Nat.mul_comm])
  rw [sum_scale] at h
  change (2*(extra k).length)*count (nonzero c.1) (tables extra ks) ≤ _ at h
  calc
    _ = (2*(extra k).length)*count (nonzero c.1) (tables extra ks) := by ac_rfl
    _ ≤ _ := h

/-- Exact scaled lower bound for arbitrary tensor shapes with nonzero
distinguished coefficient, counting an explicitly enumerated grid of
independent weight tables. Extra coordinate tables may be arbitrary
lists; for the uniform F3 distribution take complete duplicate-free
lists of all such functions. -/
theorem tensor_bound (extra : (k : Nat) → List (Fin k → Fin 3))
    (shape : List Nat) (c : Tensor shape) (h : (pivot shape c).val ≠ 0) :
    2^shape.length*(tables extra shape).length ≤
      3^shape.length*good extra shape c := by
  induction shape with
  | nil =>
    change 1 ≤ count (nonzero c) [()]
    change 1 ≤ total [if c.val != 0 then 1 else 0]
    change c.val ≠ 0 at h
    simp [h,total]
  | cons k ks ih =>
    have hp := ih c.1 h
    have hg := good_step extra k ks c
    rw [tables_length]
    exact probability_step ks.length (tables extra ks).length
      (good extra ks c.1) (extra k).length (good extra (k::ks) c) hp hg

end RiemannR230Probability

#print axioms RiemannR230Probability.eval_line
#print axioms RiemannR230Probability.tables_length
#print axioms RiemannR230Probability.good_step
#print axioms RiemannR230Probability.tensor_bound
