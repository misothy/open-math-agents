import Mathlib
open scoped BigOperators
namespace RiemannR263

section PolynomialIdentity
variable {I R : Type*} [DecidableEq I] [CommRing R]

def mon (x : I → R) (s : Finset I) : R := ∏ i ∈ s, x i

theorem mon_insert_absent (x : I → R) (s : Finset I) (i : I)
    (hi : i ∉ s) : mon x (insert i s)=x i*mon x s := by
  simp [mon,Finset.prod_insert,hi]

theorem mon_erase (x : I → R) (s : Finset I) (i : I)
    (hi : i ∈ s) : mon x s=x i*mon x (s.erase i) := by
  calc
    mon x s = mon x (insert i (s.erase i)) := by rw [Finset.insert_erase hi]
    _ = x i*mon x (s.erase i) := mon_insert_absent x (s.erase i) i (by simp)

theorem mon_normalization (x : I → R) (s : Finset I) (i : I) :
    x i*mon x s = mon x (insert i s) +
      (x i^2-x i)*(if i ∈ s then mon x (s.erase i) else 0) := by
  by_cases hi : i ∈ s
  · rw [Finset.insert_eq_of_mem hi,if_pos hi,mon_erase x s i hi]
    ring
  · rw [if_neg hi,mon_insert_absent x s i hi,mul_zero,add_zero]

def qEval (x : I → R) (c : Finset I → R) (S : Finset (Finset I)) : R :=
  ∑ s ∈ S, c s*mon x s

def normMul (x : I → R) (c : Finset I → R) (S : Finset (Finset I)) (i : I) : R :=
  ∑ s ∈ S, c s*mon x (insert i s)

def partial (x : I → R) (c : Finset I → R) (S : Finset (Finset I)) (i : I) : R :=
  ∑ s ∈ S, c s*(if i ∈ s then mon x (s.erase i) else 0)

theorem affine_term (x : I → R) (c : Finset I → R) (S : Finset (Finset I)) (i : I) :
    x i*qEval x c S=normMul x c S i+(x i^2-x i)*partial x c S i := by
  -- The normalized multiplication is the weighted sum of the inserted monomials.
  unfold qEval normMul partial
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  calc
    x i*(c s*mon x s)=c s*(x i*mon x s) := by ring
    _ = c s*mon x (insert i s)+(x i^2-x i)*(c s*(if i ∈ s then mon x (s.erase i) else 0)) := by
      rw [mon_normalization]
      ring

variable [Fintype I]

def normAffine (x : I → R) (c : Finset I → R) (S : Finset (Finset I)) (p : R) : R :=
  qEval x c S-p*(∑ i : I,normMul x c S i)

def certificate (x : I → R) (c : Finset I → R) (S : Finset (Finset I))
    (p y : R) (u : I → R) : R :=
  y*qEval x c S+p*(∑ i : I,u i*partial x c S i)

theorem affine_normalization (x : I → R) (c : Finset I → R) (S : Finset (Finset I)) (p : R) :
    (1-p*(∑ i : I,x i))*qEval x c S =
      normAffine x c S p-p*(∑ i : I,(x i^2-x i)*partial x c S i) := by
  calc
    (1-p*(∑ i : I,x i))*qEval x c S =
      qEval x c S-p*(∑ i : I,x i*qEval x c S) := by
        rw [←Finset.sum_mul]
        ring
    _ = normAffine x c S p-p*(∑ i : I,(x i^2-x i)*partial x c S i) := by
      have h : (∑ i : I,x i*qEval x c S) =
          ∑ i : I,(normMul x c S i+(x i^2-x i)*partial x c S i) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact affine_term x c S i
      rw [h,Finset.sum_add_distrib]
      unfold normAffine
      ring

theorem certificate_zero (x : I → R) (c : Finset I → R) (S : Finset (Finset I)) (p : R) :
    certificate x c S p 0 (fun _ => 0)=0 := by simp [certificate]

theorem certificate_full (x : I → R) (c : Finset I → R) (S : Finset (Finset I))
    (p : R) (hn : normAffine x c S p=1) :
    certificate x c S p (1-p*(∑ i : I,x i)) (fun i => x i^2-x i)=1 := by
  unfold certificate
  rw [affine_normalization,hn]
  ring

theorem boolean_affine (x : I → R) (c : Finset I → R) (S : Finset (Finset I))
    (p : R) (hb : ∀ i, x i^2-x i=0) :
    (1-p*(∑ i : I,x i))*qEval x c S=normAffine x c S p := by
  rw [affine_normalization]
  simp [hb]

end PolynomialIdentity

section Recurrence
variable {R : Type*} [CommRing R]

-- This is the exact relation used by the symmetric coefficient recurrence.
theorem coefficient_step (p a b v : R) (d : ℕ)
    (h : b=p*(d:R)*a*v) (hv : (1-p*(d:R))*v=1) :
    b-p*(d:R)*(a+b)=0 := by
  calc
    b-p*(d:R)*(a+b)=(1-p*(d:R))*b-p*(d:R)*a := by ring
    _ = p*(d:R)*a*((1-p*(d:R))*v)-p*(d:R)*a := by rw [h]; ring
    _ = 0 := by rw [hv]; ring

theorem reciprocal_distinct (p v : R) (hp : p ≠ 0) (hv : (1-p)*v=1) :
    v ≠ 1 := by
  intro h
  rw [h,mul_one] at hv
  apply hp
  linear_combination -hv

theorem linear_leaf_required (p : R) (a b : R) (hp : p ≠ 0)
    (ha : a=1) (hb : (1-p)*b=1) : a ≠ b := by
  rw [ha]
  exact Ne.symm (reciprocal_distinct p b hp hb)

end Recurrence

end RiemannR263

#print axioms RiemannR263.mon_insert_absent
#print axioms RiemannR263.mon_erase
#print axioms RiemannR263.mon_normalization
#print axioms RiemannR263.affine_term
#print axioms RiemannR263.affine_normalization
#print axioms RiemannR263.certificate_zero
#print axioms RiemannR263.certificate_full
#print axioms RiemannR263.boolean_affine
#print axioms RiemannR263.coefficient_step
#print axioms RiemannR263.reciprocal_distinct
#print axioms RiemannR263.linear_leaf_required
