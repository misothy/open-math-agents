import Std

/-! R234: finite adaptive challenge tree with explicit truth and deviation
labels. The polynomial root bound is an input to the local branching
condition, not an axiom of Lean. Early rejection is padded to full depth. -/
namespace RiemannR234

inductive Tree where
  | abort : Tree
  | node : Bool → List (Bool × Tree) → Tree

def total : List Nat → Nat
  | [] => 0
  | x::xs => x + total xs

def mass (q : Nat) : List Nat → Nat
  | [] => 1
  | _::ds => q * mass q ds

def floorCount (q : Nat) : List Nat → Nat
  | [] => 1
  | d::ds => (q-d) * floorCount q ds

def badCount (xs : List (Bool × Tree)) : Nat :=
  total (xs.map (fun x => if x.1 then 0 else 1))

def rejects (q : Nat) : List Nat → Bool → Tree → Nat
  | [], b, _ => if b then 0 else 1
  | d::ds, _, .abort => mass q (d::ds)
  | _::ds, _, .node _ xs => total (xs.map (fun x => rejects q ds x.1 x.2))

def deviations (q : Nat) : List Nat → Tree → Nat
  | [], _ => 0
  | d::ds, .abort => mass q (d::ds)
  | d::ds, .node wrong xs =>
    if wrong then mass q (d::ds)
    else total (xs.map (fun x => deviations q ds x.2))

def Valid (q : Nat) : List Nat → Bool → Tree → Prop
  | [], _, _ => True
  | _::_, _, .abort => True
  | d::ds, b, .node wrong xs =>
    xs.length = q ∧
    (∀ x ∈ xs, Valid q ds x.1 x.2) ∧
    (if wrong then q-d ≤ badCount xs
     else b = true ∧ ∀ x ∈ xs, x.1 = true)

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

theorem sum_scale {A : Type} (xs : List A) (f : A → Nat) (k : Nat) :
    total (xs.map (fun x => k*f x)) = k * total (xs.map f) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih,Nat.mul_add]

theorem sum_const {A : Type} (xs : List A) (k : Nat) :
    total (xs.map (fun _ => k)) = xs.length*k := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih,Nat.succ_mul,Nat.add_comm]

theorem floor_le_mass (q : Nat) (ds : List Nat) :
    floorCount q ds ≤ mass q ds := by
  induction ds with
  | nil => exact Nat.le_refl _
  | cons d ds ih =>
    exact Nat.mul_le_mul (Nat.sub_le q d) ih

theorem false_rejection (q : Nat) (ds : List Nat) (t : Tree)
    (h : Valid q ds false t) :
    floorCount q ds ≤ rejects q ds false t := by
  induction ds generalizing t with
  | nil => exact Nat.le_refl _
  | cons d ds ih =>
    cases t with
    | abort => exact floor_le_mass q (d::ds)
    | node wrong xs =>
      change xs.length = q ∧ (∀ x ∈ xs, Valid q ds x.1 x.2) ∧
        (if wrong then q-d ≤ badCount xs else false = true ∧ ∀ x ∈ xs, x.1 = true) at h
      cases wrong with
      | false => simp at h
      | true =>
        have hb : q-d ≤ badCount xs := h.2.2
        have hs := sum_le xs
          (fun x => floorCount q ds * (if x.1 then 0 else 1))
          (fun x => rejects q ds x.1 x.2) (by
            intro x hx
            have hv := h.2.1 x hx
            cases he : x.1
            · have hh : Valid q ds false x.2 := by simpa [he] using hv
              simpa [he] using ih x.2 hh
            · simp [he])
        rw [sum_scale] at hs
        change floorCount q ds * badCount xs ≤ _ at hs
        change (q-d)*floorCount q ds ≤ _
        calc
          _ ≤ badCount xs * floorCount q ds := Nat.mul_le_mul_right _ hb
          _ = floorCount q ds * badCount xs := Nat.mul_comm _ _
          _ ≤ _ := hs

theorem deviations_le_mass (q : Nat) (ds : List Nat) (b : Bool) (t : Tree)
    (h : Valid q ds b t) : deviations q ds t ≤ mass q ds := by
  induction ds generalizing b t with
  | nil => simp [deviations,mass]
  | cons d ds ih =>
    cases t with
    | abort => exact Nat.le_refl _
    | node wrong xs =>
      change xs.length = q ∧ (∀ x ∈ xs, Valid q ds x.1 x.2) ∧ _ at h
      cases wrong with
      | true => exact Nat.le_refl _
      | false =>
        change total (xs.map (fun x => deviations q ds x.2)) ≤ q * mass q ds
        have hs := sum_le xs (fun x => deviations q ds x.2)
          (fun _ => mass q ds) (fun x hx => ih x.1 x.2 (h.2.1 x hx))
        rwa [sum_const,h.1] at hs

/-- At a deviating node, the root-count condition is enough to lower
bound rejection, even if the entering claim is true. -/
theorem wrong_rejection (q d : Nat) (ds : List Nat) (b : Bool)
    (xs : List (Bool × Tree)) (h : Valid q (d::ds) b (.node true xs)) :
    floorCount q (d::ds) ≤ rejects q (d::ds) b (.node true xs) := by
  change xs.length = q ∧ (∀ x ∈ xs, Valid q ds x.1 x.2) ∧ q-d ≤ badCount xs at h
  have hs := sum_le xs
    (fun x => floorCount q ds * (if x.1 then 0 else 1))
    (fun x => rejects q ds x.1 x.2) (by
      intro x hx
      have hv := h.2.1 x hx
      cases he : x.1
      · have hh : Valid q ds false x.2 := by simpa [he] using hv
        simpa [he] using false_rejection q ds x.2 hh
      · simp [he])
  rw [sum_scale] at hs
  change floorCount q ds * badCount xs ≤ _ at hs
  change (q-d)*floorCount q ds ≤ _
  calc
    _ ≤ badCount xs * floorCount q ds := Nat.mul_le_mul_right _ h.2.2
    _ = floorCount q ds * badCount xs := Nat.mul_comm _ _
    _ ≤ _ := hs

/-- Exact integer-scaled first-deviation rigidity for the entire adaptive
tree. No independence of prover messages is assumed. -/
theorem rigidity (q : Nat) (ds : List Nat) (t : Tree)
    (h : Valid q ds true t) :
    floorCount q ds * deviations q ds t ≤ mass q ds * rejects q ds true t := by
  induction ds generalizing t with
  | nil => simp [floorCount,deviations,mass,rejects]
  | cons d ds ih =>
    cases t with
    | abort =>
      change floorCount q (d::ds) * mass q (d::ds) ≤
        mass q (d::ds) * mass q (d::ds)
      exact Nat.mul_le_mul_right _ (floor_le_mass q (d::ds))
    | node wrong xs =>
      cases wrong with
      | true =>
        have hh := wrong_rejection q d ds true xs h
        change floorCount q (d::ds) * mass q (d::ds) ≤
          mass q (d::ds) * rejects q (d::ds) true (.node true xs)
        rw [Nat.mul_comm (floorCount q (d::ds))]
        exact Nat.mul_le_mul_left _ hh
      | false =>
        change xs.length = q ∧ (∀ x ∈ xs, Valid q ds x.1 x.2) ∧
          true = true ∧ ∀ x ∈ xs, x.1 = true at h
        have hs := sum_le xs
          (fun x => floorCount q ds * deviations q ds x.2)
          (fun x => mass q ds * rejects q ds x.1 x.2) (by
            intro x hx
            have he := h.2.2.2 x hx
            have hv : Valid q ds true x.2 := by simpa [he] using h.2.1 x hx
            simpa [he] using ih x.2 hv)
        rw [sum_scale,sum_scale] at hs
        change (q-d)*floorCount q ds * total (xs.map (fun x => deviations q ds x.2)) ≤
          q*mass q ds * total (xs.map (fun x => rejects q ds x.1 x.2))
        calc
          _ = (q-d)*(floorCount q ds * total (xs.map (fun x => deviations q ds x.2))) := by ac_rfl
          _ ≤ (q-d)*(mass q ds * total (xs.map (fun x => rejects q ds x.1 x.2))) :=
            Nat.mul_le_mul_left _ hs
          _ ≤ q*(mass q ds * total (xs.map (fun x => rejects q ds x.1 x.2))) :=
            Nat.mul_le_mul_right _ (Nat.sub_le q d)
          _ = _ := by ac_rfl

theorem floor_positive (q : Nat) (ds : List Nat)
    (h : ∀ d ∈ ds, d < q) : 0 < floorCount q ds := by
  induction ds with
  | nil => simp [floorCount]
  | cons d ds ih =>
    exact Nat.mul_pos (Nat.sub_pos_of_lt (h d (by simp)))
      (ih (fun e he => h e (by simp [he])))

theorem perfect_rigidity (q : Nat) (ds : List Nat) (t : Tree)
    (hd : ∀ d ∈ ds, d < q) (h : Valid q ds true t)
    (hr : rejects q ds true t = 0) : deviations q ds t = 0 := by
  have he := rigidity q ds t h
  rw [hr,Nat.mul_zero] at he
  have hp := floor_positive q ds hd
  by_cases hn : deviations q ds t = 0
  · exact hn
  · have hh : 0 < floorCount q ds * deviations q ds t :=
      Nat.mul_pos hp (Nat.pos_of_ne_zero hn)
    omega

end RiemannR234

#print axioms RiemannR234.false_rejection
#print axioms RiemannR234.deviations_le_mass
#print axioms RiemannR234.wrong_rejection
#print axioms RiemannR234.rigidity
#print axioms RiemannR234.perfect_rigidity
