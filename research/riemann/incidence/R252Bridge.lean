import R252

open scoped BigOperators
namespace RiemannR252Bridge
open RiemannR252

variable {I A G R : Type} [Fintype I] [DecidableEq I] [DecidableEq A]
  [DecidableEq G] [Fintype G] [Fintype R]

def rowSupport (v : I → A) : Finset (I × A) :=
  Finset.univ.image (fun i => (i,v i))

def coords (s : Finset (I × A)) : Finset I := s.image Prod.fst

theorem row_mem (v : I → A) (i : I) (a : A) :
    (i,a) ∈ rowSupport v ↔ a = v i := by
  constructor
  · intro h
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
    have e : j = i := congrArg Prod.fst he
    subst j
    exact (congrArg Prod.snd he).symm
  · intro h
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by simp [h]⟩

theorem row_coords (v : I → A) : coords (rowSupport v) = Finset.univ := by
  ext i
  constructor
  · intro _
    exact Finset.mem_univ _
  · intro _
    exact Finset.mem_image.mpr ⟨(i,v i),(row_mem v i _).mpr rfl,rfl⟩

theorem coords_nonempty (s : Finset (I × A)) (h : s.Nonempty) :
    (coords s).Nonempty := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x.1,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩

theorem coords_disjoint (v : I → A) (s t : Finset (I × A))
    (hs : s ⊆ rowSupport v) (ht : t ⊆ rowSupport v) (hd : Disjoint s t) :
    Disjoint (coords s) (coords t) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  obtain ⟨⟨j,a⟩,ha,hji⟩ := Finset.mem_image.mp hi
  obtain ⟨⟨k,b⟩,hb,hki⟩ := Finset.mem_image.mp hj
  change j=i at hji
  change k=i at hki
  subst j
  subst k
  have ea := (row_mem v i a).mp (hs ha)
  have eb := (row_mem v i b).mp (ht hb)
  rw [ea] at ha
  rw [eb] at hb
  exact (Finset.disjoint_left.mp hd) ha hb

noncomputable def fiber (row : R → I → A) (S : Finset I) (v : I → A) : Finset R := by
  classical
  exact Finset.univ.filter (fun r => ∀ i ∈ S, row r i = v i)

theorem users_fiber (row : R → I → A) (T : R → Tree (I × A) G)
    (s : G → Finset (I × A)) (good : ∀ r, Good s (T r))
    (outputs : ∀ r, support (T r) = rowSupport (row r))
    (g : G) (r0 : R) (hr0 : r0 ∈ users T g) :
    users T g ⊆ fiber row (coords (s g)) (row r0) := by
  classical
  have h0 : g ∈ gates (T r0) := (Finset.mem_filter.mp hr0).2
  have hs0 : s g ⊆ rowSupport (row r0) := by
    rw [← outputs]
    exact gate_subset s (T r0) (good r0) g h0
  intro r hr
  have h : g ∈ gates (T r) := (Finset.mem_filter.mp hr).2
  have hs : s g ⊆ rowSupport (row r) := by
    rw [← outputs]
    exact gate_subset s (T r) (good r) g h
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro i hi
  obtain ⟨⟨j,a⟩,ha,hji⟩ := Finset.mem_image.mp hi
  change j=i at hji
  subst j
  exact ((row_mem (row r) i a).mp (hs ha)).symm.trans
    ((row_mem (row r0) i a).mp (hs0 ha))

theorem actual_capacity (row : R → I → A) (T : R → Tree (I × A) G)
    (s : G → Finset (I × A)) (P : Finset I → Nat)
    (good : ∀ r, Good s (T r))
    (outputs : ∀ r, support (T r) = rowSupport (row r))
    (regular : ∀ S v, (fiber row S v).Nonempty →
      (fiber row S v).card * P S = Fintype.card R)
    (g : G) :
    (users T g).card * P (coords (s g)) ≤ Fintype.card R := by
  classical
  by_cases h : (users T g).Nonempty
  · obtain ⟨r,hr⟩ := h
    have hs := users_fiber row T s good outputs g r hr
    have he := regular (coords (s g)) (row r) ⟨r,hs hr⟩
    rw [← he]
    exact Nat.mul_le_mul_right _ (Finset.card_le_card hs)
  · have he : users T g = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [he]

def ready (a : I → Nat) : Tree (I × A) G → Nat
  | .leaf l => a l.1
  | .fork _ x y => max (ready a x) (ready a y) + 1

/-- All feasible labeled trees obey the weighted deadline-table inequalities. -/
theorem deadline_lower (a : I → Nat) (s : G → Finset (I × A))
    (P w : Finset I → Nat) (D : Nat → Finset I → Nat)
    (leaf : ∀ h i, a i ≤ h → D h {i} = 0)
    (split : ∀ h X Y, X.Nonempty → Y.Nonempty → Disjoint X Y →
      D (h+1) (X ∪ Y) ≤ P (X ∪ Y) * w (X ∪ Y) + D h X + D h Y)
    (v : I → A) (t : Tree (I × A) G) (good : Good s t)
    (sub : support t ⊆ rowSupport v) (h : Nat) (time : ready a t ≤ h) :
    D h (coords (support t)) ≤
      treeCost (fun g => P (coords (s g)) * w (coords (s g))) t := by
  induction t generalizing h with
  | leaf l =>
    have ht : a l.1 ≤ h := time
    simpa [support,coords,treeCost] using Nat.le_of_eq (leaf h l.1 ht)
  | fork g x y ix iy =>
    change Good s x ∧ Good s y ∧ Disjoint (support x) (support y) ∧
      s g = support (.fork g x y) at good
    have sx : support x ⊆ rowSupport v := Finset.subset_union_left.trans sub
    have sy : support y ⊆ rowSupport v := Finset.subset_union_right.trans sub
    cases h with
    | zero => simp [ready] at time
    | succ k =>
      have tx : ready a x ≤ k := by
        have hmx := le_max_left (ready a x) (ready a y)
        simp only [ready] at time
        omega
      have ty : ready a y ≤ k := by
        have hmy := le_max_right (ready a x) (ready a y)
        simp only [ready] at time
        omega
      have hx := ix good.1 sx k tx
      have hy := iy good.2.1 sy k ty
      have hd := coords_disjoint v _ _ sx sy good.2.2.1
      have hl := split k (coords (support x)) (coords (support y))
        (coords_nonempty _ (support_nonempty x)) (coords_nonempty _ (support_nonempty y)) hd
      have hs : coords (support (.fork g x y)) =
          coords (support x) ∪ coords (support y) := by simp [coords,support,Finset.image_union]
      rw [← hs] at hl
      rw [treeCost, good.2.2.2]
      exact hl.trans (by omega)

/-- Lower bound with actual codeword outputs, projection regularity,
and input-arrival/deadline-table conditions. -/
theorem code_deadline_lower (row : R → I → A) (T : R → Tree (I × A) G)
    (s : G → Finset (I × A)) (P w : Finset I → Nat) (a : I → Nat)
    (D : Nat → Finset I → Nat) (h : Nat) (hR : 0 < Fintype.card R)
    (good : ∀ r, Good s (T r))
    (outputs : ∀ r, support (T r) = rowSupport (row r))
    (regular : ∀ S v, (fiber row S v).Nonempty →
      (fiber row S v).card * P S = Fintype.card R)
    (leaf : ∀ h i, a i ≤ h → D h {i} = 0)
    (split : ∀ h X Y, X.Nonempty → Y.Nonempty → Disjoint X Y →
      D (h+1) (X ∪ Y) ≤ P (X ∪ Y) * w (X ∪ Y) + D h X + D h Y)
    (time : ∀ r, ready a (T r) ≤ h) :
    D h Finset.univ ≤ ∑ g : G, w (coords (s g)) := by
  apply incidence_lower T s (fun g => P (coords (s g))) (fun g => w (coords (s g)))
    (D h Finset.univ) hR good
  · intro r
    have hl := deadline_lower a s P w D leaf split (row r) (T r) (good r)
      (by rw [outputs]) h (time r)
    rw [outputs, row_coords] at hl
    exact hl
  · exact actual_capacity row T s P good outputs regular

end RiemannR252Bridge
#print axioms RiemannR252Bridge.row_mem
#print axioms RiemannR252Bridge.row_coords
#print axioms RiemannR252Bridge.coords_nonempty
#print axioms RiemannR252Bridge.coords_disjoint
#print axioms RiemannR252Bridge.users_fiber
#print axioms RiemannR252Bridge.actual_capacity
#print axioms RiemannR252Bridge.deadline_lower
#print axioms RiemannR252Bridge.code_deadline_lower
