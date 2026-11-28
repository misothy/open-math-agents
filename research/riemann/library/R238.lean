import R236

namespace RiemannR238
open RiemannR234 (total sum_le sum_scale sum_const)
open RiemannR236 (Tree score terms Valid maxList mem_le_max sum_le_length_max sum_add weighted_bound adaptive_frontier)

theorem sum_eq_point {A : Type} (xs : List A) (f g : A → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x)
    (he : total (xs.map f) = total (xs.map g)) :
    ∀ x ∈ xs, f x = g x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht : ∀ x ∈ xs, f x ≤ g x := fun x hx => h x (by simp [hx])
    have hs := sum_le xs f g ht
    simp only [List.map_cons,total] at he
    have e1 : f a = g a := by omega
    have e2 : total (xs.map f) = total (xs.map g) := by omega
    intro x hx
    rcases List.mem_cons.mp hx with hx | hx
    · subst x
      exact e1
    · exact ih ht e2 x hx

theorem max_eq_point (xs : List Nat)
    (he : total xs = xs.length * maxList xs) :
    ∀ x ∈ xs, x = maxList xs := by
  have hh : total (xs.map (fun x => x)) =
      total (xs.map (fun _ => maxList xs)) := by
    rw [sum_const]
    simpa using he
  exact sum_eq_point xs (fun x => x) (fun _ => maxList xs)
    (fun x hx => mem_le_max xs x hx) hh

/-- Equality in the weighted induction bound propagates through
every child of strictly positive weight, without conditions on
zero-weight children. -/
theorem weighted_eq_point {A : Type} (xs : List A) (w b : A → Nat)
    (c D K m : Nat)
    (h : ∀ x ∈ xs, 0 < w x → c*b x + m*K ≤ c*D)
    (he : c*total (xs.map (fun x => w x*b x)) +
      (m*K)*total (xs.map w) = (c*D)*total (xs.map w)) :
    ∀ x ∈ xs, 0 < w x → c*b x + m*K = c*D := by
  let f := fun x => c*(w x*b x)+(m*K)*w x
  let g := fun x => (c*D)*w x
  have hl : ∀ x ∈ xs, f x ≤ g x := by
    intro x hx
    by_cases hw : w x = 0
    · simp [f,g,hw]
    · have hb := Nat.mul_le_mul_right (w x) (h x hx (Nat.pos_of_ne_zero hw))
      rw [Nat.add_mul] at hb
      calc
        f x = (c*b x)*w x+(m*K)*w x := by dsimp [f]; ac_rfl
        _ ≤ g x := hb
  have hs : total (xs.map f) = total (xs.map g) := by
    dsimp [f,g]
    rw [sum_add,sum_scale,sum_scale,sum_scale]
    exact he
  intro x hx hp
  have e := sum_eq_point xs f g hl hs x hx
  have e' : (c*b x+m*K)*w x = (c*D)*w x := by
    rw [Nat.add_mul]
    calc
      _ = f x := by dsimp [f]; ac_rfl
      _ = g x := e
      _ = _ := rfl
  by_cases hn : c*b x+m*K = c*D
  · exact hn
  · rcases Nat.lt_or_gt_of_ne hn with hlt | hlt
    · have hh := Nat.mul_lt_mul_of_pos_right hlt hp
      omega
    · have hh := Nat.mul_lt_mul_of_pos_right hlt hp
      omega

/-- Equality in the global frontier forces all local non-midpoint
costs equal, the local rigidity exactly K, and each reached child
to attain its own frontier. -/
theorem node_equality (n c D K m b : Nat) (mid : Nat × Tree)
    (others : List (Nat × Tree)) (hn : 0 < n)
    (h : Valid n c D K (m+1) (.node b mid others))
    (he : c*b+(m+1)*K = c*D) :
    total (terms D others) = n*K ∧
    (∀ x ∈ others, c*(x.1*score D x.2) = n*K) ∧
    (∀ x ∈ mid::others, 0 < x.1 → c*score D x.2+m*K = c*D) := by
  obtain ⟨hl,hw,hb,hk,hch⟩ := h
  have hchild : ∀ x ∈ mid::others, 0 < x.1 → c*score D x.2+m*K ≤ c*D :=
    fun x hx hp => adaptive_frontier n c D K m hn x.2 (hch x hx hp)
  have ha := weighted_bound (mid::others) Prod.fst (fun x => score D x.2) c D K m hchild
  change c*total (terms D (mid::others)) +
    (m*K)*total ((mid::others).map Prod.fst) ≤ (c*D)*total ((mid::others).map Prod.fst) at ha
  rw [hw] at ha
  have hroot : c*(n*b)+(m*K)*n+n*K = (c*D)*n := by
    calc
      _ = (c*b+(m+1)*K)*n := by
        rw [Nat.succ_mul,Nat.add_mul,Nat.add_mul]
        ac_rfl
      _ = _ := by rw [he]
  have hm := sum_le_length_max (terms D others)
  have hlen : (terms D others).length = c := by simp [terms,hl]
  rw [hlen] at hm
  have hupper : c*maxList (terms D others) ≤ n*K := by
    rw [← hb,Nat.mul_add] at ha
    omega
  have hsum : total (terms D others) = n*K := by omega
  have hmax : c*maxList (terms D others) = n*K := by omega
  have hpoint : ∀ x ∈ others, c*(x.1*score D x.2) = n*K := by
    intro x hx
    have hx' : x.1*score D x.2 ∈ terms D others :=
      List.mem_map.mpr ⟨x,hx,rfl⟩
    have hme : total (terms D others) = (terms D others).length*maxList (terms D others) := by
      rw [hlen,hsum,hmax]
    rw [max_eq_point (terms D others) hme _ hx',hmax]
  have hwe : c*total (terms D (mid::others)) +
    (m*K)*total ((mid::others).map Prod.fst) =
      (c*D)*total ((mid::others).map Prod.fst) := by
    rw [hw,← hb,Nat.mul_add,hmax]
    omega
  exact ⟨hsum,hpoint,weighted_eq_point (mid::others) Prod.fst
    (fun x => score D x.2) c D K m hchild hwe⟩

/-- Exact rational schedule equations, without division. U is c times
the scaled child rejection probability at a frontier equality node. -/
theorem node_schedule (n c D K m b : Nat) (mid : Nat × Tree)
    (others : List (Nat × Tree)) (hn : 0 < n)
    (h : Valid n c D K (m+1) (.node b mid others))
    (he : c*b+(m+1)*K = c*D) :
    (∀ x ∈ others, x.1*(c*D-m*K) = n*K) ∧
    mid.1*(c*D-m*K)+c*(n*K) = n*(c*D-m*K) ∧
    (∀ x ∈ mid::others, 0 < x.1 → c*score D x.2+m*K = c*D) := by
  obtain ⟨_,hpoint,hchild⟩ := node_equality n c D K m b mid others hn h he
  obtain ⟨hl,hw,_,_,_⟩ := h
  have hp : ∀ x ∈ others, x.1*(c*D-m*K) = n*K := by
    intro x hx
    by_cases hz : x.1 = 0
    · have hh := hpoint x hx
      simp [hz] at hh
      simp [hz,← hh]
    · have hs := hchild x (by simp [hx]) (Nat.pos_of_ne_zero hz)
      have hs' : c*score D x.2 = c*D-m*K := by omega
      calc
        _ = x.1*(c*score D x.2) := by rw [hs']
        _ = c*(x.1*score D x.2) := by ac_rfl
        _ = n*K := hpoint x hx
  have hs : (c*D-m*K)*total (others.map Prod.fst) = c*(n*K) := by
    have hh : total (others.map (fun x => (c*D-m*K)*x.1)) =
        total (others.map (fun _ => n*K)) := by
      congr 1
      apply List.map_congr_left
      intro x hx
      simpa [Nat.mul_comm] using hp x hx
    rw [sum_scale,sum_const,hl] at hh
    exact hh
  change mid.1+total (others.map Prod.fst) = n at hw
  refine ⟨hp,?_,hchild⟩
  calc
    _ = (c*D-m*K)*mid.1+(c*D-m*K)*total (others.map Prod.fst) := by
      rw [hs,Nat.mul_comm (c*D-m*K) mid.1]
    _ = (c*D-m*K)*(mid.1+total (others.map Prod.fst)) := by
      rw [Nat.mul_add]
    _ = _ := by rw [hw,Nat.mul_comm]

/-- Every positive-weight descendant follows the same depth-specific
schedule equations. Zero-probability branches are unconstrained. -/
def Schedule (n c D K : Nat) : Nat → Tree → Prop
  | 0, .leaf => True
  | 0, .node .. => False
  | _+1, .leaf => False
  | m+1, .node _ mid others =>
    (∀ x ∈ others, x.1*(c*D-m*K) = n*K) ∧
    mid.1*(c*D-m*K)+c*(n*K) = n*(c*D-m*K) ∧
    (∀ x ∈ mid::others, 0 < x.1 → Schedule n c D K m x.2)

theorem unique_schedule (n c D K m : Nat) (hn : 0 < n)
    (t : Tree) (h : Valid n c D K m t)
    (he : c*score D t+m*K = c*D) :
    Schedule n c D K m t := by
  induction m generalizing t with
  | zero =>
    cases t with
    | leaf => trivial
    | node b mid others => exact False.elim h
  | succ m ih =>
    cases t with
    | leaf => exact False.elim h
    | node b mid others =>
      obtain ⟨hp,hm,hch⟩ := node_schedule n c D K m b mid others hn h he
      refine ⟨hp,hm,?_⟩
      intro x hx hw
      exact ih x.2 (h.2.2.2.2 x hx hw) (hch x hx hw)

end RiemannR238

#print axioms RiemannR238.sum_eq_point
#print axioms RiemannR238.max_eq_point
#print axioms RiemannR238.weighted_eq_point
#print axioms RiemannR238.node_equality
#print axioms RiemannR238.node_schedule
#print axioms RiemannR238.unique_schedule
