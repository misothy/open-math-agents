import R228

/-! R232: local certificates for overlap-sensitive normalization.
The coefficient interpolation is over arbitrary additive operations;
the support certificate concerns syntactic block sets, not cancellation. -/
namespace RiemannR232

abbrev Context (I D : Type) := I → Option D

def restrict {I D : Type} (c : Context I D) (x : I → D) : I → D :=
  fun i => (c i).getD (x i)

def trim {I D : Type} [DecidableEq I] (c : Context I D) (V : List I) :
    Context I D := fun i => if i ∈ V then c i else none

def freeze {I D : Type} [DecidableEq I] (c : Context I D)
    (J : List I) (x : I → D) : Context I D :=
  fun i => match c i with
    | some d => some d
    | none => if i ∈ J then some (x i) else none

def Local {I D K : Type} (V : List I) (f : (I → D) → K) : Prop :=
  ∀ x y, (∀ i ∈ V, x i = y i) → f x = f y

theorem trim_correct {I D K : Type} [DecidableEq I] (V : List I)
    (f : (I → D) → K) (h : Local V f) (c : Context I D) (x : I → D) :
    f (restrict (trim c V) x) = f (restrict c x) := by
  apply h
  intro i hi
  simp [restrict,trim,hi]

theorem freeze_correct {I D : Type} [DecidableEq I] (c : Context I D)
    (J : List I) (x : I → D) :
    restrict (freeze c J x) x = restrict c x := by
  funext i
  cases h : c i with
  | none => by_cases hi : i ∈ J <;> simp [freeze,restrict,h,hi]
  | some d => simp [freeze,restrict,h]

def Remaining {I D : Type} (V : List I) (c : Context I D) (i : I) : Prop :=
  i ∈ V ∧ c i = none

def overlap {I : Type} [DecidableEq I] (U V : List I) : List I :=
  U.filter (fun i => decide (i ∈ V))

theorem overlap_removed {I D : Type} [DecidableEq I]
    (U V : List I) (c : Context I D) (x : I → D) (i : I) :
    ¬ (Remaining U (freeze c (overlap U V) x) i ∧
       Remaining V (freeze c (overlap U V) x) i) := by
  rintro ⟨⟨hu,he⟩,⟨hv,_⟩⟩
  have hj : i ∈ overlap U V := by simp [overlap,hu,hv]
  cases h : c i <;> simp [freeze,h,hj] at he

theorem freeze_preserves {I D : Type} [DecidableEq I]
    (c : Context I D) (J : List I) (x : I → D) (i : I) (d : D)
    (h : c i = some d) : freeze c J x i = some d := by
  simp [freeze,h]

theorem trim_remaining {I D : Type} [DecidableEq I]
    (V : List I) (c : Context I D) (i : I) :
    Remaining V (trim c V) i ↔ Remaining V c i := by
  by_cases h : i ∈ V <;> simp [Remaining,trim,h]

/-- Restricting a local product at the overlap of its syntactic supports
preserves the original value at the selected point. The remaining
supports are disjoint, even after trimming contexts to each child. -/
theorem product_step {I D K : Type} [DecidableEq I]
    (U V : List I) (f g : (I → D) → K)
    (hf : Local U f) (hg : Local V g) (mul : K → K → K)
    (c : Context I D) (x : I → D) :
    let a := freeze c (overlap U V) x
    mul (f (restrict (trim a U) x)) (g (restrict (trim a V) x)) =
      mul (f (restrict c x)) (g (restrict c x)) ∧
    ∀ i, ¬ (Remaining U (trim a U) i ∧ Remaining V (trim a V) i) := by
  dsimp only
  constructor
  · rw [trim_correct U f hf,trim_correct V g hg,freeze_correct]
  · intro i
    rw [trim_remaining,trim_remaining]
    exact overlap_removed U V c x i

open RiemannR228 (sum indicator indicator_true indicator_false sum_one_coordinate)

/-- Exact finite interpolation at a unique matching block assignment.
The list is a duplicate-free enumeration of possible branch keys. -/
theorem interpolation_at_point {D K : Type} (keys : List D)
    (hn : keys.Nodup) (x : D) (hx : x ∈ keys)
    (z : K) (add : K → K → K)
    (hl : ∀ a, add z a = a) (hr : ∀ a, add a z = a)
    (value : D → K) :
    sum z add (keys.map (fun d => indicator (fun t => t = x) z (value d) d)) =
      value x := by
  apply sum_one_coordinate z add hl hr keys hn x hx
  · exact indicator_true _ _ _ _ rfl
  · intro t _ ht
    exact indicator_false _ _ _ _ ht

end RiemannR232

#print axioms RiemannR232.trim_correct
#print axioms RiemannR232.freeze_correct
#print axioms RiemannR232.overlap_removed
#print axioms RiemannR232.trim_remaining
#print axioms RiemannR232.product_step
#print axioms RiemannR232.interpolation_at_point
