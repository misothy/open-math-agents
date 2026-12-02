import Mathlib
open scoped BigOperators
namespace RiemannR254
variable {R : Type} [CommRing R]

def weight (b : Bool) (x : R) : R := if b then x else 1-x

def gated (b a : Bool) (x : R) : R :=
  if b = true ∧ a = false then 0 else weight a x

theorem weight_sum (x : R) : (∑ a : Bool, weight a x)=1 := by
  simp [Fintype.sum_bool,weight]

theorem gated_sum (b : Bool) (x : R) :
    (∑ a : Bool, gated b a x) = if b then x else 1 := by
  cases b <;> simp [Fintype.sum_bool,gated,weight]

variable {I J : Type} [Fintype I] [DecidableEq I]

theorem partition_unity (x : I → R) :
    (∑ a : I → Bool, ∏ i : I, weight (a i) (x i))=1 := by
  rw [← Fintype.prod_sum (fun i a => weight a (x i))]
  simp only [weight_sum, Finset.prod_const_one]

theorem free_visible_sum (b : I → Bool) (x : I → R) :
    (∑ a : I → Bool, ∏ i : I, gated (b i) (a i) (x i)) =
      ∏ i : I, if b i then x i else 1 := by
  rw [← Fintype.prod_sum (fun i a => gated (b i) a (x i))]
  simp only [gated_sum]

theorem gated_product (b a : I → Bool) (x : I → R) :
    (∏ i : I, gated (b i) (a i) (x i)) =
      if ∀ i, b i = true → a i = true then (∏ i : I, weight (a i) (x i)) else 0 := by
  classical
  by_cases h : ∀ i, b i = true → a i = true
  · rw [if_pos h]
    apply Finset.prod_congr rfl
    intro i hi
    have hn : ¬ (b i = true ∧ a i = false) := by
      rintro ⟨hb,ha⟩
      have hh := h i hb
      simp [ha] at hh
    simp [gated,hn]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨i,hi,hj⟩ := h
    have hj' : a i = false := by cases he : a i <;> simp_all
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [gated,hi,hj'])

variable [Fintype J] [DecidableEq J]

def clause (S : J → Finset I) (bad : J → I → Bool) (x : I → R) (j : J) : R :=
  ∏ i ∈ S j, weight (bad j i) (x i)

def canonical (S : J → Finset I) (pick : (I → Bool) → J)
    (x : I → R) (j : J) : R :=
  ∑ a : I → Bool, if pick a = j then
    (∏ i ∈ (S j)ᶜ, weight (a i) (x i)) else 0

/-- Exact first-falsified-clause certificate, for any valid choice
of a falsified clause per assignment. No Boolean-axiom reduction. -/
theorem canonical_identity (S : J → Finset I) (bad : J → I → Bool)
    (pick : (I → Bool) → J) (x : I → R)
    (valid : ∀ a i, i ∈ S (pick a) → a i = bad (pick a) i) :
    (∑ j : J, clause S bad x j * canonical S pick x j)=1 := by
  classical
  calc
    _ = ∑ j : J, ∑ a : I → Bool, if pick a = j then
          clause S bad x j * (∏ i ∈ (S j)ᶜ, weight (a i) (x i)) else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      unfold canonical
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      split_ifs <;> simp
    _ = ∑ a : I → Bool, ∑ j : J, if pick a = j then
          clause S bad x j * (∏ i ∈ (S j)ᶜ, weight (a i) (x i)) else 0 :=
      Finset.sum_comm
    _ = ∑ a : I → Bool, ∏ i : I, weight (a i) (x i) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [Finset.sum_eq_single (pick a)]
      · rw [if_pos rfl]
        have hf : clause S bad x (pick a) =
            ∏ i ∈ S (pick a), weight (a i) (x i) := by
          apply Finset.prod_congr rfl
          intro i hi
          rw [valid a i hi]
        rw [hf]
        exact Finset.prod_mul_prod_compl (S (pick a)) (fun i => weight (a i) (x i))
      · intro j hj hn
        rw [if_neg (Ne.symm hn)]
      · simp
    _ = 1 := partition_unity x

def permutationProduct (x : Fin n → Fin n → R) (p : Equiv.Perm (Fin n)) : R :=
  ∏ ij : Fin n × Fin n, if p ij.1 = ij.2 then x ij.1 ij.2 else 1

theorem permutation_product (x : Fin n → Fin n → R) (p : Equiv.Perm (Fin n)) :
    permutationProduct x p = ∏ i : Fin n, x i (p i) := by
  classical
  unfold permutationProduct
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Finset.prod_eq_single (p i)]
  · simp
  · intro j hj hn
    simp [Ne.symm hn]
  · simp

def projected (x : Fin n → Fin n → R) : R :=
  ∑ p : Equiv.Perm (Fin n), ∑ a : (Fin n × Fin n) → Bool,
    ∏ ij : Fin n × Fin n, gated (decide (p ij.1=ij.2)) (a ij) (x ij.1 ij.2)

theorem projection_permanent (x : Fin n → Fin n → R) :
    projected x = ∑ p : Equiv.Perm (Fin n), ∏ i : Fin n, x i (p i) := by
  classical
  unfold projected
  apply Finset.sum_congr rfl
  intro p hp
  rw [free_visible_sum]
  simpa [permutationProduct] using permutation_product x p

/-- Hidden variables specialized to a common weight c contribute c^L;
the designated placeholder's scale cancels that factor. -/
theorem scaled_projection (x : Fin n → Fin n → R) (c k : R) (L : Nat)
    (h : k*c^L=1) :
    k*(c^L*projected x) =
      ∑ p : Equiv.Perm (Fin n), ∏ i : Fin n, x i (p i) := by
  rw [← mul_assoc,h,one_mul,projection_permanent]

/-- Formal polynomial instance (not just numerical evaluation). -/
theorem polynomial_projection (n : Nat) (F : Type) [CommRing F] :
    projected (fun (i j : Fin n) => (MvPolynomial.X (i,j) :
      MvPolynomial (Fin n × Fin n) F)) =
      ∑ p : Equiv.Perm (Fin n), ∏ i : Fin n, MvPolynomial.X (i,p i) := by
  exact projection_permanent _

end RiemannR254
#print axioms RiemannR254.weight_sum
#print axioms RiemannR254.gated_sum
#print axioms RiemannR254.partition_unity
#print axioms RiemannR254.free_visible_sum
#print axioms RiemannR254.gated_product
#print axioms RiemannR254.canonical_identity
#print axioms RiemannR254.permutation_product
#print axioms RiemannR254.projection_permanent
#print axioms RiemannR254.scaled_projection
#print axioms RiemannR254.polynomial_projection
