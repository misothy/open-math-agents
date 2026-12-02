import Mathlib

open scoped BigOperators
namespace RiemannR252

variable {L G R : Type} [DecidableEq L] [DecidableEq G]

inductive Tree (L G : Type) where
  | leaf : L → Tree L G
  | fork : G → Tree L G → Tree L G → Tree L G

def support : Tree L G → Finset L
  | .leaf l => {l}
  | .fork _ a b => support a ∪ support b

def gates : Tree L G → Finset G
  | .leaf _ => ∅
  | .fork g a b => insert g (gates a ∪ gates b)

def Good (s : G → Finset L) : Tree L G → Prop
  | .leaf _ => True
  | .fork g a b =>
      Good s a ∧ Good s b ∧ Disjoint (support a) (support b) ∧
        s g = support (.fork g a b)

theorem support_nonempty (t : Tree L G) : (support t).Nonempty := by
  induction t with
  | leaf l => exact ⟨l, by simp [support]⟩
  | fork g a b ha hb =>
    obtain ⟨l,hl⟩ := ha
    exact ⟨l,by simp [support,hl]⟩

theorem gate_subset (s : G → Finset L) (t : Tree L G)
    (ht : Good s t) (g : G) (hg : g ∈ gates t) :
    s g ⊆ support t := by
  induction t with
  | leaf l => simp [gates] at hg
  | fork k a b ia ib =>
    change Good s a ∧ Good s b ∧ Disjoint (support a) (support b) ∧
      s k = support (.fork k a b) at ht
    simp only [gates,Finset.mem_insert,Finset.mem_union] at hg
    rcases hg with rfl | ha | hb
    · rw [ht.2.2.2]
    · exact (ia ht.1 ha).trans Finset.subset_union_left
    · exact (ib ht.2.1 hb).trans Finset.subset_union_right

theorem gate_nonempty (s : G → Finset L) (t : Tree L G)
    (ht : Good s t) (g : G) (hg : g ∈ gates t) :
    (s g).Nonempty := by
  induction t with
  | leaf l => simp [gates] at hg
  | fork k a b ia ib =>
    change Good s a ∧ Good s b ∧ Disjoint (support a) (support b) ∧
      s k = support (.fork k a b) at ht
    simp only [gates,Finset.mem_insert,Finset.mem_union] at hg
    rcases hg with rfl | ha | hb
    · rw [ht.2.2.2]
      exact support_nonempty _
    · exact ia ht.1 ha
    · exact ib ht.2.1 hb

theorem branches_disjoint (s : G → Finset L) (a b : Tree L G)
    (ha : Good s a) (hb : Good s b) (hd : Disjoint (support a) (support b)) :
    Disjoint (gates a) (gates b) := by
  apply Finset.disjoint_left.mpr
  intro g hga hgb
  obtain ⟨l,hl⟩ := gate_nonempty s a ha g hga
  exact (Finset.disjoint_left.mp hd) (gate_subset s a ha g hga hl)
    (gate_subset s b hb g hgb hl)

theorem root_fresh (s : G → Finset L) (g : G) (a b : Tree L G)
    (h : Good s (.fork g a b)) : g ∉ gates a ∪ gates b := by
  change Good s a ∧ Good s b ∧ Disjoint (support a) (support b) ∧
    s g = support (.fork g a b) at h
  intro hg
  rcases Finset.mem_union.mp hg with ha | hb
  · obtain ⟨l,hl⟩ := support_nonempty b
    have hs : l ∈ s g := by rw [h.2.2.2]; simp [support,hl]
    exact (Finset.disjoint_left.mp h.2.2.1)
      (gate_subset s a h.1 g ha hs) hl
  · obtain ⟨l,hl⟩ := support_nonempty a
    have hs : l ∈ s g := by rw [h.2.2.2]; simp [support,hl]
    exact (Finset.disjoint_left.mp h.2.2.1) hl
      (gate_subset s b h.2.1 g hb hs)

def treeCost (w : G → Nat) : Tree L G → Nat
  | .leaf _ => 0
  | .fork g a b => w g + treeCost w a + treeCost w b

theorem tree_charge_exact (s : G → Finset L) (w : G → Nat)
    (t : Tree L G) (h : Good s t) :
    treeCost w t = ∑ g ∈ gates t, w g := by
  induction t with
  | leaf l => simp [treeCost,gates]
  | fork g a b ia ib =>
    have hf := root_fresh s g a b h
    change Good s a ∧ Good s b ∧ Disjoint (support a) (support b) ∧
      s g = support (.fork g a b) at h
    have hd := branches_disjoint s a b h.1 h.2.1 h.2.2.1
    simp only [treeCost,gates,Finset.sum_insert hf,Finset.sum_union hd,
      ia h.1,ib h.2.1]
    omega

variable [Fintype R] [Fintype G]

def users (T : R → Tree L G) (g : G) : Finset R :=
  Finset.univ.filter (fun r => g ∈ gates (T r))

theorem double_charge (T : R → Tree L G) (w : G → Nat) :
    (∑ r : R, ∑ g ∈ gates (T r), w g) =
      ∑ g : G, (users T g).card * w g := by
  classical
  calc
    _ = ∑ r : R, ∑ g : G, if g ∈ gates (T r) then w g else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [← Finset.sum_filter]
      congr 1
      ext g
      simp
    _ = ∑ g : G, ∑ r : R, if g ∈ gates (T r) then w g else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro g hg
      rw [← Finset.sum_filter]
      simp [users, mul_comm]

/-- Exact incidence lower bound: the actual non-reconvergent tree charge,
a per-output table bound and fiber capacity imply physical gate cost. -/
theorem incidence_lower (T : R → Tree L G) (s : G → Finset L)
    (p w : G → Nat) (D : Nat) (hR : 0 < Fintype.card R)
    (good : ∀ r, Good s (T r))
    (localBound : ∀ r, D ≤ treeCost (fun g => p g * w g) (T r))
    (capacity : ∀ g, (users T g).card * p g ≤ Fintype.card R) :
    D ≤ ∑ g : G, w g := by
  have h₁ : Fintype.card R * D ≤ ∑ r : R, treeCost (fun g => p g * w g) (T r) := by
    simpa [mul_comm] using
      (Finset.sum_le_sum (s := (Finset.univ : Finset R))
        (f := fun _ => D) (g := fun r => treeCost (fun g => p g * w g) (T r))
        (fun r _ => localBound r))
  have h₂ : (∑ r : R, treeCost (fun g => p g * w g) (T r)) =
      ∑ g : G, (users T g).card * (p g * w g) := by
    calc
      _ = ∑ r : R, ∑ g ∈ gates (T r), p g * w g := by
        apply Finset.sum_congr rfl
        intro r hr
        exact tree_charge_exact s _ (T r) (good r)
      _ = _ := double_charge T _
  have h₃ : (∑ g : G, (users T g).card * (p g * w g)) ≤
      Fintype.card R * ∑ g : G, w g := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro g hg
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (capacity g)
  rw [h₂] at h₁
  exact Nat.le_of_mul_le_mul_left (h₁.trans h₃) hR

end RiemannR252
#print axioms RiemannR252.support_nonempty
#print axioms RiemannR252.gate_subset
#print axioms RiemannR252.gate_nonempty
#print axioms RiemannR252.branches_disjoint
#print axioms RiemannR252.root_fresh
#print axioms RiemannR252.tree_charge_exact
#print axioms RiemannR252.double_charge
#print axioms RiemannR252.incidence_lower
