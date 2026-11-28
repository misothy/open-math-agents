import R234

/-! R236: adaptive challenge-distribution frontier on integer-scaled
Bellman certificates. All node rejection probabilities are represented
on a common denominator D. Branch probabilities have denominator n.
Zero-weight children need not satisfy the rigidity condition. -/
namespace RiemannR236
open RiemannR234 (total sum_le sum_scale)

def maxList : List Nat → Nat
  | [] => 0
  | x::xs => max x (maxList xs)

theorem mem_le_max (xs : List Nat) (x : Nat) (h : x ∈ xs) :
    x ≤ maxList xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with he | hm
    · subst y
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

theorem sum_le_length_max (xs : List Nat) :
    total xs ≤ xs.length * maxList xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change x + total xs ≤ (xs.length+1) * max x (maxList xs)
    rw [Nat.add_mul]
    have hh := Nat.add_le_add (Nat.le_max_left x (maxList xs)) (Nat.le_trans ih
      (Nat.mul_le_mul_left xs.length (Nat.le_max_right x (maxList xs))))
    simpa [Nat.add_comm] using hh

theorem sum_add {A : Type} (xs : List A) (f g : A → Nat) :
    total (xs.map (fun x => f x+g x)) =
      total (xs.map f)+total (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,total,ih]
    omega

/-- Weighted average of the child induction bounds. -/
theorem weighted_bound {A : Type} (xs : List A) (w b : A → Nat)
    (c D K m : Nat) (h : ∀ x ∈ xs, 0 < w x → c*b x + m*K ≤ c*D) :
    c * total (xs.map (fun x => w x*b x)) +
      (m*K)*total (xs.map w) ≤ (c*D)*total (xs.map w) := by
  have hh := sum_le xs
    (fun x => c*(w x*b x)+(m*K)*w x)
    (fun x => (c*D)*w x) (by
      intro x hx
      by_cases hw : w x = 0
      · simp [hw]
      · have hb := Nat.mul_le_mul_right (w x) (h x hx (Nat.pos_of_ne_zero hw))
        rw [Nat.add_mul] at hb
        calc
          _ = (c*b x)*w x+(m*K)*w x := by ac_rfl
          _ ≤ _ := hb)
  rw [sum_add,sum_scale,sum_scale,sum_scale] at hh
  exact hh

inductive Tree where
  | leaf
  | node (b : Nat) (mid : Nat × Tree) (others : List (Nat × Tree))

def score (D : Nat) : Tree → Nat
  | .leaf => D
  | .node b _ _ => b

def terms (D : Nat) (xs : List (Nat × Tree)) : List Nat :=
  xs.map (fun x => x.1 * score D x.2)

/-- A node certificate records the exact false-claim Bellman recurrence
and the minimum required local true-deviation rejection probability.
The recurrence's maximum is over all non-midpoint field elements. -/
def Valid (n c D K : Nat) : Nat → Tree → Prop
  | 0, .leaf => True
  | 0, .node .. => False
  | _+1, .leaf => False
  | m+1, .node b mid others =>
    others.length = c ∧
    total ((mid::others).map Prod.fst) = n ∧
    n*b + maxList (terms D others) = total (terms D (mid::others)) ∧
    n*K ≤ total (terms D others) ∧
    (∀ x ∈ mid::others, 0 < x.1 → Valid n c D K m x.2)

theorem mul_cancel_le (n a b : Nat) (hn : 0 < n)
    (h : n*a ≤ n*b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hh := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge hab) hn
    omega

/-- The full adaptive-tree frontier inequality, not merely a
telescoping sequence of independent round distributions. -/
theorem adaptive_frontier (n c D K m : Nat) (hn : 0 < n)
    (t : Tree) (h : Valid n c D K m t) :
    c*score D t + m*K ≤ c*D := by
  induction m generalizing t with
  | zero =>
    cases t with
    | leaf => simp [score]
    | node b mid others => exact False.elim h
  | succ m ih =>
    cases t with
    | leaf => exact False.elim h
    | node b mid others =>
      obtain ⟨hl,hw,hb,hk,hch⟩ := h
      have ha := weighted_bound (mid::others) Prod.fst (fun x => score D x.2)
        c D K m (fun x hx hp => ih x.2 (hch x hx hp))
      change c*total (terms D (mid::others)) +
        (m*K)*total ((mid::others).map Prod.fst) ≤
        (c*D)*total ((mid::others).map Prod.fst) at ha
      rw [hw,← hb,Nat.mul_add] at ha
      have hm := sum_le_length_max (terms D others)
      have hlen : (terms D others).length = c := by simp [terms,hl]
      rw [hlen] at hm
      have hk' := Nat.le_trans hk hm
      change c*b + (m+1)*K ≤ c*D
      apply mul_cancel_le n _ _ hn
      calc
        n*(c*b+(m+1)*K) = c*(n*b)+(m*K)*n+n*K := by
          rw [Nat.succ_mul,Nat.mul_add,Nat.mul_add]
          ac_rfl
        _ ≤ c*(n*b)+(m*K)*n+c*maxList (terms D others) :=
          Nat.add_le_add_left hk' _
        _ = c*(n*b)+c*maxList (terms D others)+(m*K)*n := by ac_rfl
        _ ≤ (c*D)*n := ha
        _ = n*(c*D) := Nat.mul_comm _ _

/-- Maximum rigidity: at the root, the local true-deviation cost is
at most the largest child score. The sum bound uses the preceding
frontier at every positive-probability child. -/
theorem max_rigidity (n c D K m : Nat) (hn : 0 < n)
    (t : Tree) (h : Valid n c D K (m+1) t) :
    (c+m)*K ≤ c*D := by
  cases t with
  | leaf => exact False.elim h
  | node b mid others =>
    obtain ⟨hl,hw,hb,hk,hch⟩ := h
    have ha := weighted_bound (mid::others) Prod.fst (fun x => score D x.2)
      c D K m (fun x hx hp => adaptive_frontier n c D K m hn x.2 (hch x hx hp))
    change c*total (terms D (mid::others)) +
      (m*K)*total ((mid::others).map Prod.fst) ≤
      (c*D)*total ((mid::others).map Prod.fst) at ha
    rw [hw] at ha
    have hs : total (terms D others) ≤ total (terms D (mid::others)) := by
      change total (terms D others) ≤ mid.1 * score D mid.2 + total (terms D others)
      omega
    have hk' := Nat.mul_le_mul_left c (Nat.le_trans hk hs)
    apply mul_cancel_le n _ _ hn
    calc
      n*((c+m)*K) = c*(n*K)+(m*K)*n := by
        rw [Nat.add_mul,Nat.mul_add]
        ac_rfl
      _ ≤ c*total (terms D (mid::others))+(m*K)*n :=
        Nat.add_le_add_right hk' _
      _ ≤ (c*D)*n := ha
      _ = n*(c*D) := Nat.mul_comm _ _

end RiemannR236

#print axioms RiemannR236.sum_le_length_max
#print axioms RiemannR236.weighted_bound
#print axioms RiemannR236.adaptive_frontier
#print axioms RiemannR236.max_rigidity
