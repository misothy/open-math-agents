import Std

/-! R235: exact Boolean-suffix collapse for the original R200
one-hot sum-check prover. Algebraic operations are parameterized.
The prefix may contain arbitrary non-Boolean field values; all its
dependence is included in the arbitrary residual function f. -/
namespace RiemannR235

def cube {K : Type} (add : K → K → K) : Nat → (List Bool → K) → K
  | 0, f => f []
  | n+1, f => add (cube add n (fun xs => f (false::xs)))
                  (cube add n (fun xs => f (true::xs)))

theorem cube_congr {K : Type} (add : K → K → K) (n : Nat)
    (f g : List Bool → K) (h : ∀ xs, f xs = g xs) :
    cube add n f = cube add n g := by
  have he : f = g := funext h
  rw [he]

theorem cube_zero {K : Type} (z : K) (add : K → K → K)
    (hz : add z z = z) (n : Nat) :
    cube add n (fun _ => z) = z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change add (cube add n (fun _ => z)) (cube add n (fun _ => z)) = z
    rw [ih,hz]

/-- Every Boolean suffix except the selected one contributes zero.
The value at that suffix can be arbitrary. -/
theorem cube_single {K : Type} (z : K) (add : K → K → K)
    (hl : ∀ v, add z v = v) (hr : ∀ v, add v z = v)
    (target : List Bool) (f : List Bool → K) :
    cube add target.length (fun xs => if xs = target then f xs else z) = f target := by
  induction target generalizing f with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · change add
        (cube add bs.length (fun xs => if false::xs = false::bs then f (false::xs) else z))
        (cube add bs.length (fun xs => if true::xs = false::bs then f (true::xs) else z)) =
        f (false::bs)
      have h1 : (fun xs : List Bool => if false::xs = false::bs then f (false::xs) else z) =
          (fun xs => if xs = bs then f (false::xs) else z) := by
        funext xs
        simp
      have h2 : (fun xs : List Bool => if true::xs = false::bs then f (true::xs) else z) =
          (fun _ => z) := by
        funext xs
        simp
      rw [h1,h2,ih,cube_zero z add (hl z),hr]
    · change add
        (cube add bs.length (fun xs => if false::xs = true::bs then f (false::xs) else z))
        (cube add bs.length (fun xs => if true::xs = true::bs then f (true::xs) else z)) =
        f (true::bs)
      have h1 : (fun xs : List Bool => if false::xs = true::bs then f (false::xs) else z) =
          (fun _ => z) := by
        funext xs
        simp
      have h2 : (fun xs : List Bool => if true::xs = true::bs then f (true::xs) else z) =
          (fun xs => if xs = bs then f (true::xs) else z) := by
        funext xs
        simp
      rw [h1,h2,cube_zero z add (hl z),ih,hl]

def literals {K : Type} (z o : K) (mul : K → K → K) :
    List Bool → List Bool → K
  | [], [] => o
  | a::as, b::bs => mul (if a = b then o else z) (literals z o mul as bs)
  | _, _ => z

theorem literals_exact {K : Type} (z o : K) (mul : K → K → K)
    (hz : ∀ v, mul z v = z) (ho : ∀ v, mul o v = v)
    (target xs : List Bool) :
    literals z o mul target xs = if xs = target then o else z := by
  induction target generalizing xs with
  | nil => cases xs <;> simp [literals]
  | cons a as ih =>
    cases xs with
    | nil => simp [literals]
    | cons b bs =>
      cases a <;> cases b <;> simp [literals,hz,ho,ih]

/-- The actual literal product on the Boolean suffix collapses the
entire hypercube sum to one evaluation of f. -/
theorem literal_suffix_collapse {K : Type} (z o : K)
    (add mul : K → K → K)
    (azl : ∀ v, add z v = v) (azr : ∀ v, add v z = v)
    (mzl : ∀ v, mul z v = z) (mzr : ∀ v, mul v z = z)
    (mol : ∀ v, mul o v = v) (mor : ∀ v, mul v o = v)
    (target : List Bool) (f : List Bool → K) :
    cube add target.length (fun xs => mul (f xs) (literals z o mul target xs)) =
      f target := by
  have he : (fun xs => mul (f xs) (literals z o mul target xs)) =
      (fun xs => if xs = target then f xs else z) := by
    funext xs
    rw [literals_exact z o mul mzl mol]
    by_cases h : xs = target <;> simp [h,mzr,mor]
  rw [he,cube_single z add azl azr]

/-- A zero row makes every residual evaluation zero, even for
arbitrary prefix challenges. -/
theorem zero_row {K : Type} (z : K) (add mul : K → K → K)
    (az : add z z = z) (mz : ∀ v, mul v z = z)
    (n : Nat) (f : List Bool → K) :
    cube add n (fun xs => mul (f xs) z) = z := by
  simp only [mz]
  exact cube_zero z add az n

end RiemannR235

#print axioms RiemannR235.cube_single
#print axioms RiemannR235.literals_exact
#print axioms RiemannR235.literal_suffix_collapse
#print axioms RiemannR235.zero_row
