import Mathlib
open scoped BigOperators

namespace RiemannR257R259

abbrev Table (I : Type) := I → ZMod 2

def agreesOutside {I : Type} (H : Set I) (x y : Table I) : Prop :=
  ∀ i, i ∉ H → x i = y i

def supported {I : Type} (H : Set I) (x : Table I) : Prop :=
  ∀ i, i ∉ H → x i = 0

theorem difference_supported {I : Type} (H : Set I) (x y : Table I)
    (h : agreesOutside H x y) : supported H (y - x) := by
  intro i hi
  change y i - x i = 0
  rw [← h i hi, sub_self]

theorem no_collision {I : Type} (H : Set I) (C : Table I → ℕ) (s1 s2 : ℕ)
    (hcomp : ∀ x y, C y ≤ C x + C (y - x) + 1)
    (hlocal : ∀ u, supported H u → C u + s1 + 1 < s2)
    (x y : Table I) (hx : C x ≤ s1) (hy : s2 ≤ C y) :
    ¬ agreesOutside H x y := by
  intro h
  have hc := hcomp x y
  have hl := hlocal (y-x) (difference_supported H x y h)
  omega

def accepts {I : Type} (H : Set I) (A : Set (Table I)) (x : Table I) : Prop :=
  ∃ y ∈ A, agreesOutside H y x

theorem decoder_yes {I : Type} (H : Set I) (A : Set (Table I)) (x : Table I)
    (hx : x ∈ A) : accepts H A x := by
  exact ⟨x, hx, fun _ _ => rfl⟩

theorem decoder_no {I : Type} (H : Set I) (A B : Set (Table I)) (x : Table I)
    (hx : x ∈ B)
    (hsep : ∀ y ∈ A, ∀ z ∈ B, ¬ agreesOutside H y z) :
    ¬ accepts H A x := by
  rintro ⟨y,hy,h⟩
  exact hsep y hy x hx h

section Sparse
variable {I J : Type} [Fintype I] [DecidableEq I]

def sparseTable (T : Finset I) : Table I :=
  fun i => if i ∈ T then 1 else 0

def syndrome (col : I → J → ZMod 2) (x : Table I) (j : J) : ZMod 2 :=
  ∑ i : I, x i * col i j

theorem sparse_support (T : Finset I) :
    (Finset.univ.filter (fun i => sparseTable T i ≠ 0)).card = T.card := by
  classical
  have h : Finset.univ.filter (fun i => sparseTable T i ≠ 0) = T := by
    ext i
    by_cases hi : i ∈ T <;> simp [sparseTable,hi]
  rw [h]

theorem sparse_syndrome (col : I → J → ZMod 2) (T : Finset I) (j : J) :
    syndrome col (sparseTable T) j = ∑ i ∈ T, col i j := by
  classical
  calc
    syndrome col (sparseTable T) j =
        ∑ i : I, if i ∈ T then col i j else 0 := by
      unfold syndrome
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i ∈ T <;> simp [sparseTable, hi]
    _ = ∑ i ∈ Finset.univ.filter (fun i => i ∈ T), col i j := by
      rw [Finset.sum_filter]
    _ = ∑ i ∈ T, col i j := by
      have h : Finset.univ.filter (fun i => i ∈ T) = T := by
        ext i
        simp
      rw [h]

theorem sparse_representative (col : I → J → ZMod 2) (y : J → ZMod 2)
    (T : Finset I) (r : ℕ) (ht : T.card ≤ r)
    (hspan : ∀ j, y j = ∑ i ∈ T, col i j) :
    ∃ x : Table I, (Finset.univ.filter (fun i => x i ≠ 0)).card ≤ r ∧
      ∀ j, syndrome col x j = y j := by
  refine ⟨sparseTable T, ?_, ?_⟩
  · rw [sparse_support]
    exact ht
  · intro j
    rw [sparse_syndrome, hspan j]
end Sparse

section Cells
variable {I J R : Type} [AddCommGroup R]

def cellEval (S : I → Finset J) (t : J → R) (i : I) : R :=
  ∑ j ∈ S i, t j

theorem private_injective (S : I → Finset J) (p : I → J)
    (hp : ∀ i j, p j ∈ S i ↔ i = j) : Function.Injective p := by
  intro i j h
  apply (hp i j).mp
  rw [← h]
  exact (hp i i).mpr rfl

theorem private_surjective (S : I → Finset J) (p : I → J)
    (hp : ∀ i j, p j ∈ S i ↔ i = j) :
    Function.Surjective (cellEval (R:=R) S) := by
  classical
  intro y
  let t : J → R := fun j => if h : ∃ i, p i = j then y (Classical.choose h) else 0
  refine ⟨t, funext fun i => ?_⟩
  unfold cellEval
  rw [Finset.sum_eq_single (p i)]
  · have h : ∃ j, p j = p i := ⟨i,rfl⟩
    have hm : p (Classical.choose h) ∈ S i := by
      rw [Classical.choose_spec h]
      exact (hp i i).mpr rfl
    have he : i = Classical.choose h := (hp i _).mp hm
    simp only [t, dif_pos h]
    exact congrArg y he.symm
  · intro j hj hne
    have hn : ¬ ∃ k, p k = j := by
      rintro ⟨k,hk⟩
      have hki : i = k := (hp i k).mp (by rwa [hk])
      exact hne (hk.symm.trans (congrArg p hki.symm))
    simp [t,hn]
  · intro hnot
    exact (hnot ((hp i i).mpr rfl)).elim

theorem cell_add (S : I → Finset J) (x y : J → R) :
    cellEval S (x+y) = cellEval S x + cellEval S y := by
  funext i
  simp [cellEval, Finset.sum_add_distrib]

theorem cell_sub (S : I → Finset J) (x y : J → R) :
    cellEval S (x-y) = cellEval S x - cellEval S y := by
  funext i
  simp [cellEval, Finset.sum_sub_distrib]

def fiberEquiv (S : I → Finset J) (a b : I → R) (u : J → R)
    (hu : cellEval S u = b-a) :
    {t : J → R // cellEval S t = a} ≃ {t : J → R // cellEval S t = b} where
  toFun t := ⟨t.1+u, by
    simp only [cell_add, t.2, hu]
    abel⟩
  invFun t := ⟨t.1-u, by
    simp only [cell_sub, t.2, hu]
    abel⟩
  left_inv t := by
    apply Subtype.ext
    simp
  right_inv t := by
    apply Subtype.ext
    simp

theorem equal_fiber_card (S : I → Finset J) (p : I → J)
    (hp : ∀ i j, p j ∈ S i ↔ i = j) (a b : I → R) :
    Nat.card {t : J → R // cellEval S t = a} =
      Nat.card {t : J → R // cellEval S t = b} := by
  obtain ⟨u,hu⟩ := private_surjective (R:=R) S p hp (b-a)
  exact Nat.card_congr (fiberEquiv S a b u hu)

end Cells

section Leaves
variable {I : Type}

theorem sum_dom (p u : I → ℝ) (s : Finset I) (e : ℝ)
    (h : ∀ i ∈ s, (1-e)*u i ≤ p i) :
    (1-e)*(∑ i ∈ s, u i) ≤ ∑ i ∈ s, p i := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum h

theorem event_gap [Fintype I] (p u : I → ℝ) (s : Finset I) (e : ℝ)
    (hp : ∑ i : I, p i = 1) (hu : ∑ i : I, u i = 1)
    (hu0 : ∀ i, 0 ≤ u i) (he : 0 ≤ e)
    (hdom : ∀ i, (1-e)*u i ≤ p i) :
    |(∑ i ∈ s, p i) - (∑ i ∈ s, u i)| ≤ e := by
  classical
  let t : Finset I := Finset.univ \ s
  have hdis : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro i hi ht
    exact (Finset.mem_sdiff.mp ht).2 hi
  have hUnion : s ∪ t = Finset.univ := by
    ext i
    by_cases hi : i ∈ s <;> simp [t,hi]
  have hpsum : (∑ i ∈ s, p i) + (∑ i ∈ t, p i) = 1 := by
    rw [← Finset.sum_union hdis, hUnion, hp]
  have husum : (∑ i ∈ s, u i) + (∑ i ∈ t, u i) = 1 := by
    rw [← Finset.sum_union hdis, hUnion, hu]
  have hnon : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg (fun i _ => hu0 i)
  have htnon : 0 ≤ ∑ i ∈ t, u i := Finset.sum_nonneg (fun i _ => hu0 i)
  have hule : (∑ i ∈ s, u i) ≤ 1 := by linarith
  have ha := sum_dom p u s e (fun i _ => hdom i)
  have hb := sum_dom p u t e (fun i _ => hdom i)
  have hprod0 := mul_nonneg he hnon
  have hprod1 : e * (∑ i ∈ s, u i) ≤ e := by
    nlinarith [mul_nonneg he (sub_nonneg.mpr hule)]
  have hbridge : e * (∑ i ∈ t, u i) = e - e * (∑ i ∈ s, u i) := by
    rw [show (∑ i ∈ t, u i) = 1 - (∑ i ∈ s, u i) by linarith]
    ring
  rw [abs_le]
  constructor <;> nlinarith
end Leaves

end RiemannR257R259

#print axioms RiemannR257R259.difference_supported
#print axioms RiemannR257R259.no_collision
#print axioms RiemannR257R259.decoder_yes
#print axioms RiemannR257R259.decoder_no
#print axioms RiemannR257R259.sparse_support
#print axioms RiemannR257R259.sparse_syndrome
#print axioms RiemannR257R259.sparse_representative
#print axioms RiemannR257R259.private_injective
#print axioms RiemannR257R259.private_surjective
#print axioms RiemannR257R259.cell_add
#print axioms RiemannR257R259.cell_sub
#print axioms RiemannR257R259.fiberEquiv
#print axioms RiemannR257R259.equal_fiber_card
#print axioms RiemannR257R259.sum_dom
#print axioms RiemannR257R259.event_gap
