import Mathlib

/-! R194/R232/R233: actual finite assignment enumeration and propagation,
single-block interpolation, and the factored interpolation resource bound. -/
namespace RiemannR246
open Finset
open scoped BigOperators

variable {I D : Type*} [DecidableEq I]

abbrev Assignment (A : Finset I) (D : Type*) := {i // i ∈ A} → D

def restrict {A E : Finset I} (h : A ⊆ E) (c : Assignment E D) :
    Assignment A D := fun i => c ⟨i.1,h i.2⟩

noncomputable def extend [Nonempty D] {A E : Finset I} (c : Assignment A D) : Assignment E D :=
  fun i => if h : i.1 ∈ A then c ⟨i.1,h⟩ else Classical.choice inferInstance

theorem restrict_extend [Nonempty D] {A E : Finset I} (h : A ⊆ E)
    (c : Assignment A D) : restrict h (extend (E:=E) c) = c := by
  funext i
  simp [restrict,extend,i.2]

theorem restrict_surjective [Nonempty D] {A E : Finset I} (h : A ⊆ E) :
    Function.Surjective (restrict (D:=D) h) :=
  fun c => ⟨extend c,restrict_extend h c⟩

theorem assignment_count [Fintype D] (A : Finset I) :
    Fintype.card (Assignment A D) = (Fintype.card D)^A.card := by
  classical
  simp [Assignment,Fintype.card_fun]

/-- Every expanded assignment is exactly one old context plus its
fresh coordinates. This is a genuine bijection, not a counting premise. -/
def splitAssignment (A E : Finset I) (h : A ⊆ E) :
    Assignment E D ≃ Assignment A D × Assignment (E \ A) D where
  toFun c := (restrict h c,restrict Finset.sdiff_subset c)
  invFun p i := if hi : i.1 ∈ A then p.1 ⟨i.1,hi⟩
                else p.2 ⟨i.1,Finset.mem_sdiff.mpr ⟨i.2,hi⟩⟩
  left_inv c := by
    funext i
    by_cases hi : i.1 ∈ A <;> simp [hi,restrict]
  right_inv p := by
    apply Prod.ext
    · funext i
      simp [restrict,i.2]
    · funext i
      have hi := (Finset.mem_sdiff.mp i.2).2
      simp [restrict,hi]

theorem transition_count [Fintype D] (A O : Finset I) :
    Fintype.card (Assignment A D × Assignment ((A ∪ O) \ A) D) =
      (Fintype.card D)^(A ∪ O).card := by
  rw [← Fintype.card_congr (splitAssignment (D:=D) A (A ∪ O) Finset.subset_union_left)]
  exact assignment_count _

/-- Finite reachable domain sets follow the actual root/edge propagation.
No topological unfolding or independent-domain assumption. -/
inductive DomainReach {G : Type*} (root : G) (edge : G → G → Prop)
    (V O : G → Finset I) : G → Finset I → Prop
  | start : DomainReach root edge V O root ∅
  | step {g u : G} {A : Finset I} :
      DomainReach root edge V O g A → edge g u →
      DomainReach root edge V O u ((A ∪ O g) ∩ V u)

/-- At each edge the expanded context can be chosen only if its old
restriction was reached. This is the actual full-branch state relation. -/
inductive StateReach {G : Type*} (root : G) (edge : G → G → Prop)
    (V O : G → Finset I) (D : Type*) : (g : G) → (A : Finset I) → Assignment A D → Prop
  | start (c : Assignment (∅ : Finset I) D) : StateReach root edge V O D root ∅ c
  | step {g u : G} {A : Finset I} (c : Assignment (A ∪ O g) D) :
      StateReach root edge V O D g A (restrict Finset.subset_union_left c) →
      edge g u →
      StateReach root edge V O D u ((A ∪ O g) ∩ V u) (restrict Finset.inter_subset_left c)

theorem state_domain {G : Type*} {root : G} {edge : G → G → Prop}
    {V O : G → Finset I} {g : G} {A : Finset I} {c : Assignment A D}
    (h : StateReach root edge V O D g A c) : DomainReach root edge V O g A := by
  induction h with
  | start => exact .start
  | step c _ he ih => exact .step ih he

/-- Every assignment on a reachable domain really is reachable; this
closes the Cartesian-product assumption in the R232 resource formula. -/
theorem domain_all_states [Nonempty D] {G : Type*} {root : G} {edge : G → G → Prop}
    {V O : G → Finset I} {g : G} {A : Finset I}
    (h : DomainReach root edge V O g A) :
    ∀ c : Assignment A D, StateReach root edge V O D g A c := by
  induction h with
  | start => intro c; exact .start c
  | @step g u A h he ih =>
    intro c
    let b : Assignment (A ∪ O g) D := extend c
    have hb : restrict Finset.inter_subset_left b = c := restrict_extend _ c
    rw [← hb]
    exact .step b (ih _) he

theorem reachable_exact [Nonempty D] {G : Type*} {root : G} {edge : G → G → Prop}
    {V O : G → Finset I} {g : G} {A : Finset I} {c : Assignment A D} :
    StateReach root edge V O D g A c ↔ DomainReach root edge V O g A :=
  ⟨state_domain,fun h => domain_all_states h c⟩

/-- Exact state count on a duplicate-free collection of domains;
each key has its domain as part of the dependent pair. -/
theorem state_count [Fintype D] (ds : Finset (Finset I)) :
    Fintype.card (Σ A : {A // A ∈ ds}, Assignment A.1 D) =
      ∑ A ∈ ds, (Fintype.card D)^A.card := by
  classical
  rw [Fintype.card_sigma]
  simp only [assignment_count]
  exact (Finset.sum_subtype ds (fun x => Iff.rfl)
    (fun A => (Fintype.card D)^A.card)).symm

/-- Trimming can commute through one edge when child support is nested. -/
theorem path_trim (A V U O : Finset I) (h : U ⊆ V) :
    ((A ∩ V) ∪ O) ∩ U = (A ∪ O) ∩ U := by
  ext i
  simp only [mem_inter,mem_union]
  constructor
  · rintro ⟨ha,hu⟩
    exact ⟨ha.elim (fun h => Or.inl h.1) Or.inr,hu⟩
  · rintro ⟨ha,hu⟩
    exact ⟨ha.elim (fun ha => Or.inl ⟨ha,h hu⟩) Or.inr,hu⟩

section Interpolation
variable {R : Type*} [CommRing R] [Fintype D] [DecidableEq D]

def overwrite (x : I → D) : List I → (I → D) → I → D
  | [],c => c
  | i::is,c => overwrite x is (Function.update c i (x i))

/-- The factorized interpolation tree: one variable per level. The leaf
F is the product of the two recursively normalized child states. -/
def interp (basis : I → D → D → R) (F : (I → D) → R) (x : I → D) :
    List I → (I → D) → R
  | [],c => F c
  | i::is,c => ∑ a : D, basis i a (x i) *
      interp basis F x is (Function.update c i a)

theorem interp_correct (basis : I → D → D → R)
    (hb : ∀ i a b, basis i a b = if a=b then 1 else 0)
    (F : (I → D) → R) (x : I → D) (J : List I) (c : I → D) :
    interp basis F x J c = F (overwrite x J c) := by
  induction J generalizing c with
  | nil => rfl
  | cons i J ih =>
    simp only [interp,overwrite]
    rw [Finset.sum_eq_single (x i)]
    · simp [hb,ih]
    · intro a _ ha
      simp [hb,ha]
    · simp

/-- Actual one-hot basis on a block of d coordinates, with zero point
indexed by none. No characteristic or division assumption. -/
def coordinate {K : Type*} [DecidableEq K] (j : K) (a : Option K) : R :=
  if a=some j then 1 else 0

def oneHotBasis {K : Type*} [Fintype K] [DecidableEq K]
    (a b : Option K) : R :=
  match a with
  | none => 1-∑ j : K, coordinate j b
  | some j => coordinate j b

theorem onehot_delta {K : Type*} [Fintype K] [DecidableEq K] (a b : Option K) :
    oneHotBasis (R:=R) a b = if a=b then 1 else 0 := by
  cases a with
  | some j =>
    simp [oneHotBasis,coordinate,eq_comm]
  | none =>
    cases b with
    | none => simp [oneHotBasis,coordinate]
    | some j =>
      unfold oneHotBasis
      rw [Finset.sum_eq_single j]
      · simp [coordinate]
      · intro k _ hk
        simp [coordinate,Ne.symm hk]
      · simp

end Interpolation

/-- Number of terminal products and interpolation nodes in an unshared
q-ary tree. Memoization can only remove duplicate emitted states. -/
def internal (q : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => 1+q*internal q j

def cost (q j : ℕ) : ℕ := q^j+(2*q-1)*internal q j

theorem internal_exact (q j : ℕ) (hq : 1 ≤ q) :
    (q-1)*internal q j+1=q^j := by
  induction j with
  | zero => simp [internal]
  | succ j ih =>
    rw [internal,pow_succ]
    have h : q-1+1=q := Nat.sub_add_cancel hq
    calc
      (q-1)*(1+q*internal q j)+1 = (q-1+1)+q*((q-1)*internal q j) := by ring
      _ = q*((q-1)*internal q j+1) := by rw [h]; ring
      _ = q^j*q := by rw [ih]; ring

theorem cost_bound (q j : ℕ) (hq : 2 ≤ q) :
    cost q j ≤ 4*q^j := by
  have he := internal_exact q j (by omega)
  have hc : 2*q-1 ≤ 3*(q-1) := by omega
  have hm := Nat.mul_le_mul_right (internal q j) hc
  rw [Nat.mul_assoc] at hm
  unfold cost
  omega

theorem no_regression (q j : ℕ) (hq : 2 ≤ q) :
    cost q j ≤ (j+2)*q^j := by
  cases j with
  | zero => simp [cost,internal]
  | succ j =>
    cases j with
    | zero => simp [cost,internal]; omega
    | succ j =>
      have h := cost_bound q (j+1+1) hq
      exact h.trans (Nat.mul_le_mul_right _ (by omega))

theorem exact_binary_cost (j : ℕ) : cost 2 j+3=4*2^j := by
  have he := internal_exact 2 j (by decide)
  norm_num at he
  unfold cost
  norm_num
  omega

/-- Cardinal bound for two disjoint remaining supports after all overlap
blocks have been assigned. -/
theorem remaining_disjoint (U V A : Finset I) (h : U ∩ V ⊆ A) :
    Disjoint (U \ A) (V \ A) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  exact (Finset.mem_sdiff.mp hi).2 (h (Finset.mem_inter.mpr
    ⟨(Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hj).1⟩))

/-- All partial contexts on a fixed support: for each block choose
unassigned or one of q values. Exact weighted powerset cardinality. -/
theorem weighted_powerset (s : Finset I) (q : ℕ) :
    (∑ A ∈ s.powerset, q^A.card) = (q+1)^s.card := by
  simpa only [Finset.prod_const] using
    (Finset.prod_add_one (f:=fun _ : I => q) s).symm

theorem all_context_count [Fintype D] (s : Finset I) :
    Fintype.card (Σ A : {A // A ∈ s.powerset}, Assignment A.1 D) =
      (Fintype.card D+1)^s.card := by
  rw [state_count,weighted_powerset]

/-- Unequal block cardinalities: the cost includes each terminal product
and the q multiplications and q-1 additions at each internal node. -/
def mixedLeaves : List ℕ → ℕ
  | [] => 1
  | q::qs => q*mixedLeaves qs

def mixedCost : List ℕ → ℕ
  | [] => 1
  | q::qs => 2*q-1+q*mixedCost qs

theorem mixed_bound (qs : List ℕ) (h : ∀ q ∈ qs, 2≤q) :
    mixedCost qs+3 ≤ 4*mixedLeaves qs := by
  induction qs with
  | nil => decide
  | cons q qs ih =>
    have hq := h q (by simp)
    have hh := ih (fun a ha => h a (by simp [ha]))
    change (2*q-1+q*mixedCost qs)+3 ≤ 4*(q*mixedLeaves qs)
    calc
      _ ≤ q*(mixedCost qs+3) := by rw [Nat.mul_add]; omega
      _ ≤ q*(4*mixedLeaves qs) := Nat.mul_le_mul_left q hh
      _ = _ := by ring

end RiemannR246

#print axioms RiemannR246.restrict_surjective
#print axioms RiemannR246.assignment_count
#print axioms RiemannR246.transition_count
#print axioms RiemannR246.reachable_exact
#print axioms RiemannR246.state_count
#print axioms RiemannR246.path_trim
#print axioms RiemannR246.interp_correct
#print axioms RiemannR246.onehot_delta
#print axioms RiemannR246.internal_exact
#print axioms RiemannR246.cost_bound
#print axioms RiemannR246.no_regression
#print axioms RiemannR246.exact_binary_cost
#print axioms RiemannR246.remaining_disjoint

#print axioms RiemannR246.weighted_powerset
#print axioms RiemannR246.all_context_count
#print axioms RiemannR246.mixed_bound
