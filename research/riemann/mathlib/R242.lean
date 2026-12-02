import Mathlib

/-! R242: finite coding characterization of the fixed common-tag model.
The two-point test is exact in exponent-two groups. The polynomial bound
uses Mathlib's actual root theorem, not an assumed root-count property. -/
namespace RiemannR242
open Finset Polynomial
open scoped BigOperators Classical

noncomputable def agreement {A X K : Type*} [AddCommGroup K]
    (tags : Finset A) (f : X → A → K) (x y : X) (v : K) : Nat := by
  classical
  exact (tags.filter (fun a => f y a - f x a = v)).card

noncomputable def normalized {X K : Type*} [AddCommGroup K]
    {m : Nat} (f : X → Fin m → K) (a : Fin m) (x : X) (i : Fin m) : K :=
  f x i - f x a

theorem normalized_eq_iff {X K : Type*} [AddCommGroup K] {m : Nat}
    (f : X → Fin m → K) (a : Fin m) (x y : X) (i : Fin m) :
    normalized f a x i = normalized f a y i ↔
      f y i - f x i = f y a - f x a := by
  unfold normalized
  constructor
  · intro h
    calc
      f y i - f x i = (f y i - f y a) - (f x i - f x a) + (f y a - f x a) := by abel
      _ = f y a - f x a := by rw [← h]; abel
  · intro h
    calc
      f x i - f x a = (f y i - f y a) - (f y i - f x i) + (f y a - f x a) := by abel
      _ = f y i - f y a := by rw [h]; abel

/-- Singleton-type lower bound. If a length-r relative signature
has fewer possible values than inputs, there is a translated collision
on r+1 distinct tags. This is the actual finite pigeonhole argument. -/
theorem relative_collision {X K : Type*} [Fintype X] [Fintype K]
    [AddCommGroup K] {m r : Nat} (f : X → Fin m → K) (a : Fin m)
    (b : Fin r → Fin m) (hb : Function.Injective b) (ha : ∀ i, b i ≠ a)
    (hcard : Fintype.card K ^ r < Fintype.card X) :
    ∃ x y : X, x ≠ y ∧
      r+1 ≤ agreement Finset.univ f x y (f y a - f x a) := by
  classical
  let sig : X → (Fin r → K) := fun x i => normalized f a x (b i)
  have hc : Fintype.card (Fin r → K) < Fintype.card X := by
    simpa using hcard
  have hn : ¬ Function.Injective sig := fun hi =>
    (not_lt_of_ge (Fintype.card_le_of_injective sig hi)) hc
  have hw : ∃ x y : X, sig x = sig y ∧ x ≠ y := by
    by_contra hh
    apply hn
    intro x y he
    by_contra hne
    exact hh ⟨x,y,he,hne⟩
  obtain ⟨x,y,hxy,hne⟩ := hw
  refine ⟨x,y,hne,?_⟩
  let B : Finset (Fin m) := Finset.univ.image b
  have hB : B.card = r := by
    simp [B, Finset.card_image_of_injective _ hb]
  have hnot : a ∉ B := by
    simp [B]
    exact fun i h => ha i h
  have hsub : insert a B ⊆ (Finset.univ.filter
      (fun i => f y i - f x i = f y a - f x a)) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simp
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (normalized_eq_iff f a x y (b j)).mp (congrFun hxy j)⟩
  have h := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot,hB] at h
  exact h

/-- The diagonal-constant cosets have minimum Hamming distance at least
m-L iff every pair of distinct input words agrees at most L times after
any constant translation (and the constant-only shifts are harmless).
This is a finite statement, not an asymptotic coding claim. -/
theorem constant_code_iff {X K : Type*} [AddCommGroup K] [DecidableEq K]
    {m L : Nat} (f : X → Fin m → K) (hL : L ≤ m) :
    (∀ x y : X, x ≠ y → ∀ v : K,
      agreement Finset.univ f x y v ≤ L) ↔
    (∀ x y : X, x ≠ y → ∀ c d : K,
      m-L ≤ (Finset.univ.filter
        (fun i => f x i + c ≠ f y i + d)).card) := by
  classical
  have hparts (x y : X) (c d : K) :
      agreement Finset.univ f x y (c-d) +
        (Finset.univ.filter (fun i => f x i + c ≠ f y i + d)).card = m := by
    have he : (fun i : Fin m => f y i - f x i = c-d) =
        (fun i : Fin m => f x i + c = f y i + d) := by
      funext i
      apply propext
      constructor
      · intro h
        calc
          f x i + c = f x i + (c-d) + d := by abel
          _ = f y i + d := by rw [← h]; abel
      · intro h
        calc
          f y i - f x i = (f y i + d) - (f x i + c) + (c-d) := by abel
          _ = c-d := by rw [← h]; abel
    have hf : agreement Finset.univ f x y (c-d) =
        (Finset.univ.filter (fun i : Fin m => f x i + c = f y i + d)).card := by
      unfold agreement
      apply congrArg Finset.card
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact Iff.of_eq (congrFun he i)
    rw [hf]
    simpa using (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (fun i => f x i + c = f y i + d))
  constructor
  · intro h x y hn c d
    have a := h x y hn (c-d)
    have b := hparts x y c d
    omega
  · intro h x y hn v
    have a := h x y hn v 0
    have b := hparts x y v 0
    rw [sub_zero] at b
    omega

/-- True polynomial root counting over an arbitrary field. -/
theorem polynomial_agreement {K A : Type*} [Field K]
    (tags : Finset A) (alpha : A → K) (hinj : Function.Injective alpha)
    (p : K[X]) (v : K) (hne : p ≠ C v) (k : Nat)
    (hdeg : (p-C v).natDegree ≤ k) :
    (tags.filter (fun a => p.eval (alpha a) = v)).card ≤ k := by
  classical
  let B := tags.filter (fun a => p.eval (alpha a) = v)
  have hsub : B.image alpha ⊆ (p-C v).roots.toFinset := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
    have ha' := (Finset.mem_filter.mp (show a ∈ tags.filter (fun a => p.eval (alpha a) = v) from ha)).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots_sub_C']
    exact ⟨hne,ha'⟩
  calc
    B.card = (B.image alpha).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (p-C v).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (p-C v).roots.card := Multiset.toFinset_card_le _
    _ ≤ (p-C v).natDegree := Polynomial.card_roots' _
    _ ≤ k := hdeg

/-- Nonconstant zero-normalized polynomial differences cannot be constant.
Degree bound for the difference after constant translation is derived,
not supplied by the caller. -/
theorem evaluation_code_bound {K A X : Type*} [Field K]
    (tags : Finset A) (alpha : A → K) (hinj : Function.Injective alpha)
    (P : X → K[X]) (hP : Function.Injective P)
    (hz : ∀ x, (P x).eval 0 = 0)
    (k : Nat) (hd : ∀ x, (P x).natDegree ≤ k)
    (x y : X) (hn : x ≠ y) (v : K) :
    agreement tags (fun x a => (P x).eval (alpha a)) x y v ≤ k := by
  classical
  let p := P y - P x
  have hne : p ≠ C v := by
    intro h
    have hv := congrArg (fun q : K[X] => q.eval 0) h
    have hv' : v = 0 := by simpa [p,hz] using hv.symm
    have he : P y = P x := by
      apply sub_eq_zero.mp
      simpa [p,hv'] using h
    exact hn (hP he).symm
  have hdeg : (p-C v).natDegree ≤ k := by
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_sub_le _ _).trans (max_le (hd y) (hd x))
    · simp
  have h := polynomial_agreement tags alpha hinj p v hne k hdeg
  simpa [agreement,p,Polynomial.eval_sub] using h

/-- Actual overlap in a common tag extension, counting pairs (input,tag).
The payload is uniquely determined. No finiteness of the ambient group
is required, only finiteness of the selected input and tag sets. -/
noncomputable def localHits {X A K : Type*} [AddCommGroup X]
    [AddCommGroup A] [AddCommGroup K] (S : Finset X) (T : Finset A)
    (f : X → A → K) (x u : X) (a : A) (v : K) : Nat := by
  classical
  exact (T.filter (fun i => x+u ∈ S ∧ i+a ∈ T ∧ f (x+u) (i+a) = f x i + v)).card

noncomputable def retained {X A K : Type*} [AddCommGroup X]
    [AddCommGroup A] [AddCommGroup K] (S : Finset X) (T : Finset A)
    (f : X → A → K) (u : X) (a : A) (v : K) : Nat :=
  ∑ x ∈ S, localHits S T f x u a v

/-- Global upper bound for every truth set, from the two independent
tag and payload code constraints. -/
theorem global_upper {X A K : Type*} [AddCommGroup X]
    [AddCommGroup A] [AddCommGroup K] (S : Finset X) (T : Finset A)
    (f : X → A → K) (L : Nat)
    (htag : ∀ a : A, a ≠ 0 → (T.filter (fun i => i+a ∈ T)).card ≤ L)
    (hcode : ∀ x y : X, x ≠ y → ∀ v : K, agreement T f x y v ≤ L)
    (u : X) (a : A) (v : K) (hn : u ≠ 0 ∨ a ≠ 0 ∨ v ≠ 0) :
    retained S T f u a v ≤ S.card * L := by
  classical
  unfold retained
  calc
    _ ≤ ∑ _x ∈ S, L := by
      apply Finset.sum_le_sum
      intro x hx
      unfold localHits
      by_cases ha : a = 0
      · subst a
        by_cases hu : u = 0
        · subst u
          have hv : v ≠ 0 := by simpa using hn
          have he : T.filter (fun i => x+0 ∈ S ∧ i+0 ∈ T ∧ f (x+0) (i+0) = f x i+v) = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro i hi
            have hh := (Finset.mem_filter.mp hi).2.2.2
            simp only [add_zero] at hh
            exact hv (add_left_cancel (show f x i + v = f x i + 0 from by simpa using hh.symm))
          rw [he,Finset.card_empty]
          exact Nat.zero_le _
        · have hxy : x ≠ x+u := by
            intro he
            exact hu (add_left_cancel (show x+u = x+0 from by simpa using he.symm))
          apply le_trans (Finset.card_le_card ?_) (hcode x (x+u) hxy v)
          intro i hi
          obtain ⟨hi,_,_,he⟩ := Finset.mem_filter.mp hi
          simp only [add_zero] at he
          exact Finset.mem_filter.mpr ⟨hi,by rw [he]; abel⟩
      · apply le_trans (Finset.card_le_card ?_) (htag a ha)
        intro i hi
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2.2.1⟩
    _ = S.card * L := by simp

theorem neg_self {G : Type*} [AddCommGroup G]
    (hexp : ∀ z : G, z+z=0) (z : G) : -z=z := by
  calc
    -z = -(z+z)+z := by abel
    _ = z := by rw [hexp z]; simp

/-- The two-input truth set realizes the exact pairwise translated agreement,
twice, using the same nonzero input shift in both directions. -/
theorem same_tag_pair_exact {X A K : Type*} [AddCommGroup X]
    [AddCommGroup A] [AddCommGroup K]
    (hX : ∀ z : X, z+z=0) (hK : ∀ z : K, z+z=0)
    (T : Finset A) (f : X → A → K) (x y : X) (hne : x ≠ y) (v : K) :
    retained ({x,y} : Finset X) T f (y-x) 0 v =
      2 * agreement T f x y v := by
  classical
  have hx : x+(y-x)=y := by abel
  have hy : y+(y-x)=x := by
    calc
      y+(y-x) = y+y+(-x) := by abel
      _ = x := by rw [hX y,neg_self hX x]; simp
  have hf1 : localHits ({x,y} : Finset X) T f x (y-x) 0 v =
      agreement T f x y v := by
    unfold localHits agreement
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,hx,add_zero]
    constructor
    · rintro ⟨hi,_,_,he⟩
      exact ⟨hi,by rw [he]; abel⟩
    · rintro ⟨hi,he⟩
      refine ⟨hi,by simp,hi,?_⟩
      calc
        f y i = f x i + (f y i - f x i) := by abel
        _ = _ := by rw [he]
  have hf2 : localHits ({x,y} : Finset X) T f y (y-x) 0 v =
      agreement T f x y v := by
    unfold localHits agreement
    apply congrArg Finset.card
    ext i
    simp only [Finset.mem_filter,hy,add_zero]
    constructor
    · rintro ⟨hi,_,_,he⟩
      refine ⟨hi,?_⟩
      calc
        f y i - f x i = -(f x i - f y i) := by abel
        _ = -v := by rw [he]; abel
        _ = v := neg_self hK v
    · rintro ⟨hi,he⟩
      refine ⟨hi,by simp,hi,?_⟩
      calc
        f x i = f y i + -(f y i - f x i) := by abel
        _ = _ := by rw [he,neg_self hK v]
  unfold retained
  rw [Finset.sum_insert (by simpa using hne),Finset.sum_singleton,hf1,hf2,two_mul]

/-- Every pair of distinct tags in a singleton fibre supplies a
nonzero tag shift retaining at least two points. -/
theorem singleton_exchange {X A K : Type*} [AddCommGroup X]
    [AddCommGroup A] [AddCommGroup K]
    (hA : ∀ z : A, z+z=0) (hK : ∀ z : K, z+z=0)
    (T : Finset A) (f : X → A → K) (x : X) (i j : A)
    (hi : i ∈ T) (hj : j ∈ T) (hne : i ≠ j) :
    ∃ a : A, ∃ v : K, a ≠ 0 ∧
      2 ≤ retained ({x} : Finset X) T f 0 a v := by
  classical
  refine ⟨j-i,f x j-f x i,sub_ne_zero.mpr hne.symm,?_⟩
  have hij : i+(j-i)=j := by abel
  have hji : j+(j-i)=i := by
    calc
      j+(j-i) = j+j+(-i) := by abel
      _ = i := by rw [hA j,neg_self hA i]; simp
  have hsub : ({i,j} : Finset A) ⊆ T.filter (fun b =>
      x+0 ∈ ({x} : Finset X) ∧ b+(j-i) ∈ T ∧
        f (x+0) (b+(j-i)) = f x b+(f x j-f x i)) := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · refine Finset.mem_filter.mpr ⟨hi,by simp,by simpa only [hij] using hj,?_⟩
      rw [add_zero,hij]
      abel
    · have he : b=j := Finset.mem_singleton.mp hb
      subst b
      refine Finset.mem_filter.mpr ⟨hj,by simp,by simpa only [hji] using hi,?_⟩
      rw [add_zero,hji]
      calc
        f x i = f x j + -(f x j-f x i) := by abel
        _ = _ := by rw [neg_self hK (f x j-f x i)]
  have hc : ({i,j} : Finset A).card = 2 := by simp [hne]
  have h := Finset.card_le_card hsub
  rw [hc] at h
  simpa [retained,localHits] using h

/-- Exact reduction of the universal common-tag overlap budget to
the constant-word coding budget, for Sidon tags and L >= 2. -/
theorem global_iff_code {X A K : Type*} [AddCommGroup X]
    [AddCommGroup A] [AddCommGroup K]
    (hX : ∀ z : X, z+z=0) (hK : ∀ z : K, z+z=0)
    (T : Finset A) (f : X → A → K) (L : Nat) (hL : 2 ≤ L)
    (htag : ∀ a : A, a ≠ 0 → (T.filter (fun i => i+a ∈ T)).card ≤ 2) :
    (∀ (S : Finset X) (u : X) (a : A) (v : K),
      u ≠ 0 ∨ a ≠ 0 ∨ v ≠ 0 → retained S T f u a v ≤ S.card*L) ↔
    (∀ x y : X, x ≠ y → ∀ v : K, agreement T f x y v ≤ L) := by
  classical
  constructor
  · intro h x y hn v
    have hu : y-x ≠ 0 := sub_ne_zero.mpr hn.symm
    have hh := h ({x,y} : Finset X) (y-x) 0 v (Or.inl hu)
    rw [same_tag_pair_exact hX hK T f x y hn v] at hh
    have hc : ({x,y} : Finset X).card = 2 := by simp [hn]
    rw [hc] at hh
    omega
  · intro h S u a v hn
    exact global_upper S T f L (fun a ha => (htag a ha).trans hL) h u a v hn

end RiemannR242

#print axioms RiemannR242.normalized_eq_iff
#print axioms RiemannR242.relative_collision
#print axioms RiemannR242.constant_code_iff
#print axioms RiemannR242.polynomial_agreement
#print axioms RiemannR242.evaluation_code_bound
#print axioms RiemannR242.global_upper

#print axioms RiemannR242.neg_self
#print axioms RiemannR242.same_tag_pair_exact
#print axioms RiemannR242.singleton_exchange
#print axioms RiemannR242.global_iff_code
