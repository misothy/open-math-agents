import R236

/-! R237: exact weighted affine error optimization.
Use centered coordinates x=r-1/2 and a=delta/2.
Only the listed elementary field consequences are needed. -/
namespace RiemannR237
open RiemannR234 (total)
open RiemannR236 (maxList sum_add)

structure Ops (F : Type) where
  z : F
  add : F → F → F
  mul : F → F → F
  add_zero : ∀ a, add a z = a
  zero_add : ∀ a, add z a = a
  mul_zero : ∀ b, mul b z = z
  zero_mul : ∀ x, mul z x = z
  add_inj : ∀ a x y, add a x = add a y → x = y
  mul_inj : ∀ b, b ≠ z → ∀ x y, mul b x = mul b y → x = y
  solve : ∀ a x, x ≠ z → ∃ b, add a (mul b x) = z

def err {F : Type} (o : Ops F) (a b x : F) : F :=
  o.add a (o.mul b x)

theorem at_center {F : Type} (o : Ops F) (a b : F) :
    err o a b o.z = a := by
  simp [err,o.mul_zero,o.add_zero]

theorem false_unique {F : Type} (o : Ops F) (a b : F) (ha : a ≠ o.z)
    (x y : F) (hx : err o a b x = o.z) (hy : err o a b y = o.z) : x = y := by
  by_cases hb : b = o.z
  · have he : a = o.z := by simpa [err,hb,o.zero_mul,o.add_zero] using hx
    exact False.elim (ha he)
  · apply o.mul_inj b hb
    apply o.add_inj a
    exact hx.trans hy.symm

theorem true_root {F : Type} (o : Ops F) (b : F) (hb : b ≠ o.z) (x : F) :
    err o o.z b x = o.z ↔ x = o.z := by
  constructor
  · intro h
    apply o.mul_inj b hb
    rw [o.mul_zero]
    simpa [err,o.zero_add] using h
  · intro h
    subst x
    exact at_center o _ _

def saved {F : Type} [DecidableEq F] (o : Ops F) (a b : F)
    (w : F → Nat) (xs : List F) : Nat :=
  total (xs.map (fun x => if err o a b x = o.z then w x else 0))

def lost {F : Type} [DecidableEq F] (o : Ops F) (a b : F)
    (w : F → Nat) (xs : List F) : Nat :=
  total (xs.map (fun x => if err o a b x = o.z then 0 else w x))

theorem partition {F : Type} [DecidableEq F] (o : Ops F) (a b : F)
    (w : F → Nat) (xs : List F) :
    lost o a b w xs + saved o a b w xs = total (xs.map w) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [lost,saved,List.map_cons,total] at ih ⊢
    split <;> simp_all <;> omega

theorem no_saved {F : Type} [DecidableEq F] (o : Ops F) (a b : F)
    (w : F → Nat) (xs : List F) (h : ∀ x ∈ xs, err o a b x ≠ o.z) :
    saved o a b w xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simpa [saved,total,hx] using ht

theorem saved_bound {F : Type} [DecidableEq F] (o : Ops F) (a b : F)
    (ha : a ≠ o.z) (w : F → Nat) (xs : List F) (hn : xs.Nodup) :
    saved o a b w xs ≤ maxList (xs.map w) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have hh := List.nodup_cons.mp hn
    by_cases hx : err o a b x = o.z
    · have ht : saved o a b w xs = 0 := no_saved o a b w xs (by
        intro y hy he
        exact hh.1 ((false_unique o a b ha x y hx he).symm ▸ hy))
      change (if err o a b x = o.z then w x else 0) +
        saved o a b w xs ≤ max (w x) (maxList (xs.map w))
      simp [hx,ht,Nat.le_max_left]
    · change (if err o a b x = o.z then w x else 0) +
        saved o a b w xs ≤ max (w x) (maxList (xs.map w))
      rw [if_neg hx,Nat.zero_add]
      exact Nat.le_trans (ih hh.2) (Nat.le_max_right _ _)

theorem saved_at {F : Type} [DecidableEq F] (o : Ops F) (a b : F)
    (ha : a ≠ o.z) (w : F → Nat) (xs : List F) (hn : xs.Nodup)
    (r : F) (hr : r ∈ xs) (he : err o a b r = o.z) :
    saved o a b w xs = w r := by
  induction xs with
  | nil => simp at hr
  | cons x xs ih =>
    have hh := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hr with hx | hx
    · subst x
      have ht : saved o a b w xs = 0 := no_saved o a b w xs (by
        intro y hy hy'
        exact hh.1 ((false_unique o a b ha r y he hy').symm ▸ hy))
      simp [saved,total,he,show total (xs.map (fun x => if err o a b x = o.z then w x else 0)) = 0 from ht]
    · have hne : err o a b x ≠ o.z := by
        intro h
        exact hh.1 ((false_unique o a b ha x r h he).symm ▸ hx)
      change (if err o a b x = o.z then w x else 0) + saved o a b w xs = w r
      rw [if_neg hne,Nat.zero_add,ih hh.2 hx]

theorem max_witness {F : Type} (w : F → Nat) (xs : List F)
    (h : 0 < maxList (xs.map w)) :
    ∃ r ∈ xs, w r = maxList (xs.map w) := by
  induction xs with
  | nil => simp [maxList] at h
  | cons x xs ih =>
    change 0 < max (w x) (maxList (xs.map w)) at h
    change ∃ r ∈ x::xs, w r = max (w x) (maxList (xs.map w))
    by_cases he : maxList (xs.map w) ≤ w x
    · exact ⟨x,by simp,(Nat.max_eq_left he).symm⟩
    · have hlt : w x < maxList (xs.map w) := by omega
      obtain ⟨r,hr,hw⟩ := ih (by omega)
      exact ⟨r,by simp [hr],hw.trans (Nat.max_eq_right (Nat.le_of_lt hlt)).symm⟩

/-- Exact optimal local false-claim cost. The midpoint is listed
separately, and others is any duplicate-free list of nonzero coordinates. -/
theorem false_bellman {F : Type} [DecidableEq F] (o : Ops F) (a : F)
    (ha : a ≠ o.z) (w : F → Nat) (xs : List F) (hn : xs.Nodup)
    (hz : ∀ x ∈ xs, x ≠ o.z) :
    (∀ b, total ((o.z::xs).map w) ≤
      lost o a b w (o.z::xs) + maxList (xs.map w)) ∧
    (∃ b, total ((o.z::xs).map w) =
      lost o a b w (o.z::xs) + maxList (xs.map w)) := by
  have hc : ∀ b, saved o a b w (o.z::xs) = saved o a b w xs := by
    intro b
    change (if err o a b o.z = o.z then w o.z else 0) + saved o a b w xs = _
    rw [at_center,if_neg ha,Nat.zero_add]
  constructor
  · intro b
    have hp := partition o a b w (o.z::xs)
    rw [hc b] at hp
    have hb := saved_bound o a b ha w xs hn
    omega
  · by_cases hm : maxList (xs.map w) = 0
    · refine ⟨o.z,?_⟩
      have hp := partition o a o.z w (o.z::xs)
      rw [hc o.z] at hp
      have hb := saved_bound o a o.z ha w xs hn
      omega
    · obtain ⟨r,hr,hw⟩ := max_witness w xs (Nat.pos_of_ne_zero hm)
      obtain ⟨b,hb⟩ := o.solve a r (hz r hr)
      refine ⟨b,?_⟩
      have hp := partition o a b w (o.z::xs)
      rw [hc b,saved_at o a b ha w xs hn r hr hb,hw] at hp
      exact hp.symm

theorem true_bellman {F : Type} [DecidableEq F] (o : Ops F) (b : F)
    (hb : b ≠ o.z) (w : F → Nat) (xs : List F)
    (hz : ∀ x ∈ xs, x ≠ o.z) :
    lost o o.z b w (o.z::xs) = total (xs.map w) := by
  have ht : lost o o.z b w xs = total (xs.map w) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have hx : err o o.z b x ≠ o.z :=
        fun h => hz x (by simp) ((true_root o b hb x).mp h)
      have hh := ih (fun y hy => hz y (by simp [hy]))
      change (if err o o.z b x = o.z then 0 else w x) +
        lost o o.z b w xs = w x + total (xs.map w)
      rw [if_neg hx,hh]
  change (if err o o.z b o.z = o.z then 0 else w o.z) + lost o o.z b w xs = _
  rw [at_center,if_pos rfl,Nat.zero_add,ht]

end RiemannR237

#print axioms RiemannR237.false_unique
#print axioms RiemannR237.true_root
#print axioms RiemannR237.false_bellman
#print axioms RiemannR237.true_bellman
