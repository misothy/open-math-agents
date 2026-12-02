import Mathlib

/-! R200 actual formal permanent identity and one-hot suffix collapse.
The coefficient ring is arbitrary; the formal specialization uses
MvPolynomial, not a numerical agreement argument. -/
namespace RiemannR245
open Finset
open scoped BigOperators
noncomputable section

variable {R : Type*} [CommRing R]

def bit (a : Bool) : R := if a then 1 else 0
def lit (a : Bool) (x : R) : R := if a then x else 1-x
def eqBit (x y : R) : R := 1-x-y+2*x*y

theorem lit_bit (a b : Bool) : lit a (bit (R:=R) b) = if a=b then 1 else 0 := by
  cases a <;> cases b <;> simp [lit,bit]

theorem eqBit_bit (a b : Bool) : eqBit (bit (R:=R) a) (bit b) = if a=b then 1 else 0 := by
  cases a <;> cases b <;> simp [eqBit,bit] <;> ring

variable {B : Type*} [Fintype B] [DecidableEq B]

def indicator (a : B → Bool) (y : B → R) : R := ∏ k, lit (a k) (y k)

def eqWord (x y : B → R) : R := ∏ k, eqBit (x k) (y k)

theorem indicator_bool (a b : B → Bool) :
    indicator a (fun k => bit (R:=R) (b k)) = if a=b then 1 else 0 := by
  classical
  by_cases h : a=b
  · subst b
    simp [indicator,lit_bit]
  · rw [if_neg h]
    obtain ⟨k,hk⟩ : ∃ k, a k ≠ b k := by
      by_contra! hh
      exact h (funext hh)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [lit_bit,hk])

theorem eqWord_bool (a b : B → Bool) :
    eqWord (fun k => bit (R:=R) (a k)) (fun k => bit (b k)) =
      if a=b then 1 else 0 := by
  classical
  by_cases h : a=b
  · subst b
    simp [eqWord,eqBit_bit]
  · rw [if_neg h]
    obtain ⟨k,hk⟩ : ∃ k, a k ≠ b k := by
      by_contra! hh
      exact h (funext hh)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [eqBit_bit,hk])

variable {A : Type*} [Fintype A] [LinearOrder A]

def pairs : Finset (A × A) := Finset.univ.filter (fun p => p.1 < p.2)
def distinctFactor (y : A → B → R) : R :=
  ∏ p ∈ pairs (A:=A), (1-eqWord (y p.1) (y p.2))

def rowSel (code : A → B → Bool) (X : Matrix A A R) (i : A) (y : B → R) : R :=
  ∑ j, X i j * indicator (code j) y

def witness (code : A → B → Bool) (X : Matrix A A R) (y : A → B → R) : R :=
  distinctFactor y * ∏ i, rowSel code X i (y i)

theorem row_sel_valid (code : A → B → Bool) (hc : Function.Injective code)
    (X : Matrix A A R) (i j : A) :
    rowSel code X i (fun k => bit (R:=R) (code j k)) = X i j := by
  classical
  unfold rowSel
  rw [Finset.sum_eq_single j]
  · simp [indicator_bool]
  · intro l _ hl
    have hh : code l ≠ code j := fun e => hl (hc e)
    simp [indicator_bool,hh]
  · simp

theorem row_sel_invalid (code : A → B → Bool) (X : Matrix A A R) (i : A)
    (a : B → Bool) (h : ∀ j, code j ≠ a) :
    rowSel code X i (fun k => bit (R:=R) (a k)) = 0 := by
  classical
  simp [rowSel,indicator_bool,h]

theorem distinct_injective (code : A → B → Bool) (hc : Function.Injective code)
    (f : A → A) (hf : Function.Injective f) :
    distinctFactor (fun i k => bit (R:=R) (code (f i) k)) = 1 := by
  apply Finset.prod_eq_one
  intro p hp
  have hh : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hn : code (f p.1) ≠ code (f p.2) := fun e => (ne_of_lt hh) (hf (hc e))
  simp [eqWord_bool,hn]

theorem distinct_collision (code : A → B → Bool) (f : A → A)
    (hf : ¬ Function.Injective f) :
    distinctFactor (fun i k => bit (R:=R) (code (f i) k)) = 0 := by
  classical
  unfold Function.Injective at hf
  push_neg at hf
  obtain ⟨i,j,he,hn⟩ := hf
  rcases lt_or_gt_of_ne hn with h | h
  · apply Finset.prod_eq_zero (i := (i,j))
    · simp [pairs,h]
    · simp [eqWord_bool,he]
  · apply Finset.prod_eq_zero (i := (j,i))
    · simp [pairs,h]
    · simp [eqWord_bool,he]

def encode (code : A → B → Bool) (σ : Equiv.Perm A) : A → B → Bool :=
  fun i => code (σ i)

theorem encode_injective (code : A → B → Bool) (hc : Function.Injective code) :
    Function.Injective (encode code) := by
  intro σ τ h
  ext i
  exact hc (congrFun h i)

def boolWitness (code : A → B → Bool) (X : Matrix A A R) (y : A → B → Bool) : R :=
  witness code X (fun i k => bit (y i k))

theorem witness_perm (code : A → B → Bool) (hc : Function.Injective code)
    (X : Matrix A A R) (σ : Equiv.Perm A) :
    boolWitness code X (encode code σ) = ∏ i, X i (σ i) := by
  unfold boolWitness witness encode
  rw [distinct_injective code hc σ σ.injective,one_mul]
  apply Finset.prod_congr rfl
  intro i _
  exact row_sel_valid code hc X i (σ i)

theorem witness_zero_off_image (code : A → B → Bool) (hc : Function.Injective code)
    (X : Matrix A A R) (y : A → B → Bool)
    (h : ¬ ∃ σ : Equiv.Perm A, encode code σ=y) :
    boolWitness code X y=0 := by
  classical
  by_cases hv : ∀ i, ∃ j, code j = y i
  · choose f hf using hv
    have hy : (fun i => code (f i))=y := funext hf
    by_cases hi : Function.Injective f
    · let σ : Equiv.Perm A := Equiv.ofBijective f ⟨hi,Finite.injective_iff_surjective.mp hi⟩
      exact False.elim (h ⟨σ,hy⟩)
    · rw [← hy]
      unfold boolWitness witness
      rw [distinct_collision code f hi,zero_mul]
  · push_neg at hv
    obtain ⟨i,hi⟩ := hv
    unfold boolWitness witness
    have hz : (∏ i, rowSel code X i (fun k => bit (y i k)))=0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (row_sel_invalid code X i (y i) hi)
    rw [hz,mul_zero]

/-- Boolean witness sum equals the actual permanent over every
commutative ring, including a polynomial coefficient ring. -/
theorem witness_permanent (code : A → B → Bool) (hc : Function.Injective code)
    (X : Matrix A A R) :
    (∑ y : A → B → Bool, boolWitness code X y) = X.permanent := by
  classical
  have hs : (Finset.univ.image (encode code)) ⊆ (Finset.univ : Finset (A → B → Bool)) :=
    fun _ _ => Finset.mem_univ _
  rw [← Finset.sum_subset hs (fun y _ hy =>
    witness_zero_off_image code hc X y (fun ⟨σ,hσ⟩ => hy (Finset.mem_image.mpr ⟨σ,Finset.mem_univ _,hσ⟩)))]
  rw [Finset.sum_image (fun a _ b _ hab => encode_injective code hc hab)]
  simp only [witness_perm code hc X]
  rw [← Matrix.permanent_transpose X]
  rfl

/-- This is an identity of actual multivariate polynomials, not just
a statement about their values at Boolean or one-hot matrices. -/
theorem formal_permanent (code : A → B → Bool) (hc : Function.Injective code) :
    (∑ y : A → B → Bool,
      boolWitness code (fun i j => MvPolynomial.X (R:=R) (i,j)) y) =
      Matrix.permanent (fun i j => MvPolynomial.X (R:=R) (i,j)) :=
  witness_permanent code hc _

def sparseRow (f : A → A) (c : A → R) : Matrix A A R :=
  fun i j => if j=f i then c i else 0

theorem sparse_selection (code : A → B → Bool) (f : A → A) (c : A → R)
    (i : A) (y : B → R) :
    rowSel code (sparseRow f c) i y = c i * indicator (code (f i)) y := by
  classical
  unfold rowSel sparseRow
  rw [Finset.sum_eq_single (f i)]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem sparse_witness (code : A → B → Bool) (f : A → A) (c : A → R)
    (y : A → B → R) :
    witness code (sparseRow f c) y =
      distinctFactor y * ∏ i, c i * indicator (code (f i)) (y i) := by
  simp [witness,sparse_selection]

/-! Arbitrary fixed prefix coordinates (not necessarily Boolean), and
Boolean remaining coordinates. No injectivity of chosen row labels needed. -/
variable {P Q : Type*} [Fintype Q] [DecidableEq Q]

def mixed (e : A × B ≃ P ⊕ Q) (r : P → R) (t : Q → Bool) : A → B → R :=
  fun i k => Sum.elim r (fun j => bit (t j)) (e (i,k))

def chosenTail (e : A × B ≃ P ⊕ Q) (code : A → B → Bool) (f : A → A) : Q → Bool :=
  fun j => code (f (e.symm (Sum.inr j)).1) (e.symm (Sum.inr j)).2

theorem sparse_tail_zero (e : A × B ≃ P ⊕ Q) (r : P → R)
    (code : A → B → Bool) (f : A → A) (c : A → R) (t : Q → Bool)
    (ht : t ≠ chosenTail e code f) :
    witness code (sparseRow f c) (mixed e r t) = 0 := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, t j ≠ chosenTail e code f j := by
    by_contra! hh
    exact ht (funext hh)
  let p := e.symm (Sum.inr j)
  have he : e (p.1,p.2) = Sum.inr j := by
    change e p = _
    simp [p]
  have hn : code (f p.1) p.2 ≠ t j := fun h => hj h.symm
  have hzero : indicator (code (f p.1)) (mixed e r t p.1) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ p.2)
    simp [mixed,he,lit_bit,hn]
  rw [sparse_witness]
  have hp : (∏ i, c i * indicator (code (f i)) (mixed e r t i)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ p.1) (by rw [hzero,mul_zero])
  rw [hp,mul_zero]

/-- Entire suffix sum collapses to a single actual polynomial evaluation
for weighted one-hot inputs and arbitrary challenge histories. -/
theorem sparse_suffix (e : A × B ≃ P ⊕ Q) (r : P → R)
    (code : A → B → Bool) (f : A → A) (c : A → R) :
    (∑ t : Q → Bool, witness code (sparseRow f c) (mixed e r t)) =
      witness code (sparseRow f c) (mixed e r (chosenTail e code f)) := by
  classical
  exact Finset.sum_eq_single _ (fun t _ ht => sparse_tail_zero e r code f c t ht) (by simp)

/-- Row-linearity expands the actual polynomial evaluation into weighted
one-hot terms, without requiring the chosen row labels to be distinct. -/
theorem witness_expand (code : A → B → Bool) (X : Matrix A A R)
    (y : A → B → R) :
    witness code X y =
      ∑ f : A → A, witness code (sparseRow f (fun i => X i (f i))) y := by
  classical
  unfold witness rowSel
  rw [Fintype.prod_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.sum_eq_single (f i)]
  · simp [sparseRow]
  · intro j _ hj
    simp [sparseRow,hj]
  · simp

/-- Exact general suffix decomposition into numerical row choices, valid
for ANY fixed witness subset. No permutation restriction at this stage:
non-Boolean prefixes can give a nonzero collision factor. -/
theorem general_suffix (e : A × B ≃ P ⊕ Q) (r : P → R)
    (code : A → B → Bool) (X : Matrix A A R) :
    (∑ t : Q → Bool, witness code X (mixed e r t)) =
      ∑ f : A → A, witness code (sparseRow f (fun i => X i (f i)))
        (mixed e r (chosenTail e code f)) := by
  classical
  simp_rw [witness_expand code X]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  exact sparse_suffix e r code f _

/-- On a row-choice evaluation, one formal row-homogeneous monomial
is selected. All other such monomials vanish. -/
def rowMonomial (f : A → A) : MvPolynomial (A × A) R :=
  ∏ i, MvPolynomial.X (i,f i)

def rowForm (c : (A → A) → R) : MvPolynomial (A × A) R :=
  ∑ f, MvPolynomial.C (c f) * rowMonomial f

def oneHotEval (g : A → A) (p : MvPolynomial (A × A) R) : R :=
  MvPolynomial.eval (fun ij => if ij.2=g ij.1 then 1 else 0) p

theorem row_monomial_eval (f g : A → A) :
    oneHotEval (R:=R) g (rowMonomial f) = if f=g then 1 else 0 := by
  classical
  unfold oneHotEval rowMonomial
  rw [map_prod]
  simp only [MvPolynomial.eval_X]
  by_cases h : f=g
  · subst f
    simp
  · rw [if_neg h]
    obtain ⟨i,hi⟩ : ∃ i, f i ≠ g i := by
      by_contra! hh
      exact h (funext hh)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem row_form_recovery (c : (A → A) → R) (g : A → A) :
    oneHotEval g (rowForm c) = c g := by
  classical
  unfold rowForm
  change MvPolynomial.eval _ (∑ f, MvPolynomial.C (c f) * rowMonomial f) = _
  rw [map_sum,Finset.sum_eq_single g]
  · rw [map_mul,MvPolynomial.eval_C]
    change c g * oneHotEval g (rowMonomial g) = _
    simp [row_monomial_eval]
  · intro f _ hf
    rw [map_mul,MvPolynomial.eval_C]
    change c f * oneHotEval g (rowMonomial f) = 0
    simp [row_monomial_eval,hf]
  · simp

/-- Equality of row-homogeneous formal representations is forced by
agreement on one-hot numerical matrices, even over a finite ring. -/
theorem row_form_unique (c d : (A → A) → R)
    (h : ∀ g, oneHotEval g (rowForm c) = oneHotEval g (rowForm d)) :
    c=d ∧ rowForm c=rowForm d := by
  have he : c=d := by
    funext g
    simpa only [row_form_recovery] using h g
  exact ⟨he,congrArg rowForm he⟩

end
end RiemannR245

#print axioms RiemannR245.indicator_bool
#print axioms RiemannR245.eqWord_bool
#print axioms RiemannR245.row_sel_valid
#print axioms RiemannR245.distinct_injective
#print axioms RiemannR245.distinct_collision
#print axioms RiemannR245.witness_perm
#print axioms RiemannR245.witness_zero_off_image
#print axioms RiemannR245.witness_permanent
#print axioms RiemannR245.formal_permanent
#print axioms RiemannR245.sparse_selection
#print axioms RiemannR245.sparse_tail_zero
#print axioms RiemannR245.sparse_suffix

#print axioms RiemannR245.witness_expand
#print axioms RiemannR245.general_suffix
#print axioms RiemannR245.row_monomial_eval
#print axioms RiemannR245.row_form_recovery
#print axioms RiemannR245.row_form_unique
