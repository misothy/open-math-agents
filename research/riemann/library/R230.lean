import R210

/-! R230: actual block-weight CNF and integer extension count.
The finite-field probability proof uses separate local affine-line
arithmetic. No general PIT theorem is assumed. -/
namespace RiemannR230

def emit (w : Fin 3) : List Bool :=
  if w.val = 0 then [true,false] else if w.val = 1 then [false] else []

def clauses (w : Fin 3) (selected t : Bool) : Bool :=
  (emit w).all (fun sign => !selected || (t == sign))

theorem clauses_gadget (w : Fin 3) (s t : Bool) :
    clauses w s t = RiemannR210.gadget w s t := by
  have hw : w.val = 0 ∨ w.val = 1 ∨ w.val = 2 := by omega
  rcases hw with h | h | h <;> cases s <;> cases t <;>
    simp [clauses,emit,RiemannR210.gadget,h]

def blockSat {U : Type} [DecidableEq U] (patterns : List U)
    (w : U → Fin 3) (u : U) (t : Bool) : Prop :=
  ∀ v ∈ patterns, clauses (w v) (decide (u = v)) t = true

theorem block_exact {U : Type} [DecidableEq U] (patterns : List U)
    (w : U → Fin 3) (u : U) (hu : u ∈ patterns) (t : Bool) :
    blockSat patterns w u t ↔ RiemannR210.gadget (w u) true t = true := by
  constructor
  · intro h
    have hh := h u hu
    simpa [clauses_gadget] using hh
  · intro h v hv
    by_cases he : u = v
    · subst v
      simpa [clauses_gadget] using h
    · simp [clauses_gadget,he,RiemannR210.gadget]

def allowed (w : Fin 3) : List Bool :=
  [false,true].filter (fun t => RiemannR210.gadget w true t)

theorem allowed_length (w : Fin 3) : (allowed w).length = w.val := by
  have hw : w.val = 0 ∨ w.val = 1 ∨ w.val = 2 := by omega
  rcases hw with h | h | h <;> simp [allowed,RiemannR210.gadget,h]

def weightProd : List (Fin 3) → Nat
  | [] => 1
  | w::ws => w.val * weightProd ws

def auxAssignments : List (Fin 3) → List (List Bool)
  | [] => [[]]
  | w::ws => (allowed w).flatMap (fun t => (auxAssignments ws).map (List.cons t))

def Compatible : List (Fin 3) → List Bool → Prop
  | [], [] => True
  | w::ws, t::ts => RiemannR210.gadget w true t = true ∧ Compatible ws ts
  | _, _ => False

theorem allowed_mem (w : Fin 3) (t : Bool) :
    t ∈ allowed w ↔ RiemannR210.gadget w true t = true := by
  cases t <;> simp [allowed]

theorem aux_mem (ws : List (Fin 3)) (ts : List Bool) :
    ts ∈ auxAssignments ws ↔ Compatible ws ts := by
  induction ws generalizing ts with
  | nil => cases ts <;> simp [auxAssignments,Compatible]
  | cons w ws ih =>
    cases ts with
    | nil => simp [auxAssignments,Compatible]
    | cons t ts =>
      constructor
      · intro h
        obtain ⟨v,hv,hh⟩ := List.mem_flatMap.mp h
        obtain ⟨us,hus,he⟩ := List.mem_map.mp hh
        have h1 := (List.cons.inj he).1
        have h2 := (List.cons.inj he).2
        subst v
        subst us
        exact ⟨(allowed_mem w t).mp hv,(ih ts).mp hus⟩
      · rintro ⟨h1,h2⟩
        exact List.mem_flatMap.mpr ⟨t,(allowed_mem w t).mpr h1,
          List.mem_map.mpr ⟨ts,(ih ts).mpr h2,rfl⟩⟩

theorem flat_const_length {A B : Type} (xs : List A) (f : A → List B)
    (n : Nat) (h : ∀ x ∈ xs, (f x).length = n) :
    (xs.flatMap f).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp [List.flatMap_cons,hx,ht,Nat.succ_mul,Nat.add_comm]

theorem aux_count (ws : List (Fin 3)) :
    (auxAssignments ws).length = weightProd ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change ((allowed w).flatMap (fun t => (auxAssignments ws).map (List.cons t))).length =
      w.val * weightProd ws
    rw [flat_const_length _ _ (weightProd ws) (by intro t _; simp [ih]),allowed_length]

def total : List Nat → Nat
  | [] => 0
  | x::xs => x + total xs

theorem flat_length {A B : Type} (xs : List A) (f : A → List B) :
    (xs.flatMap f).length = total (xs.map (fun x => (f x).length)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,total,ih]

/-- Enumerate one fresh auxiliary assignment for each original witness.
The original witness and seed are retained, so no projections are counted. -/
def extendFiber {W : Type} (ws : List (Fin 3)) (witnesses : List W) :
    List (W × List Bool) :=
  witnesses.flatMap (fun w => (auxAssignments ws).map (fun ts => (w,ts)))

theorem fiber_count {W : Type} (ws : List (Fin 3)) (witnesses : List W) :
    (extendFiber ws witnesses).length = witnesses.length * weightProd ws := by
  unfold extendFiber
  apply flat_const_length
  intro w _
  simp [aux_count]

def extended {Z W : Type} (seeds : List Z) (weights : Z → List (Fin 3))
    (fiber : Z → List W) : List (Z × (W × List Bool)) :=
  seeds.flatMap (fun z => (extendFiber (weights z) (fiber z)).map (fun a => (z,a)))

theorem weighted_count {Z W : Type} (seeds : List Z) (weights : Z → List (Fin 3))
    (fiber : Z → List W) :
    (extended seeds weights fiber).length =
      total (seeds.map (fun z => (fiber z).length * weightProd (weights z))) := by
  unfold extended
  rw [flat_length]
  congr 1
  apply List.map_congr_left
  intro z _
  simp [fiber_count]

def affine (a b : Fin 3) (x : Nat) : Nat := (a.val*x+b.val)%3

def nonzeroCount (a b : Fin 3) : Nat :=
  ([0,1,2].filter (fun x => affine a b x != 0)).length

/-- Every nonconstant affine line over F3 has exactly two nonzero values. -/
theorem affine_exact (a b : Fin 3) (ha : a.val ≠ 0) : nonzeroCount a b = 2 := by
  have h1 : a.val = 1 ∨ a.val = 2 := by omega
  have h2 : b.val = 0 ∨ b.val = 1 ∨ b.val = 2 := by omega
  rcases h1 with h | h <;> rcases h2 with k | k | k <;> simp [nonzeroCount,affine,h,k]

/-- Scaled induction step for the groupwise nonzero bound.
N and H count previous assignments and good previous assignments.
The extra free coordinates have F possibilities; at least two out
of three values of a selected coordinate succeed on every good prefix. -/
theorem probability_step (B N H F G : Nat)
    (hp : 2^B*N ≤ 3^B*H) (hg : 2*H*F ≤ G) :
    2^(B+1)*(N*3*F) ≤ 3^(B+1)*G := by
  rw [Nat.pow_succ,Nat.pow_succ]
  calc
    (2^B*2)*(N*3*F) = (2^B*N)*((2*3)*F) := by ac_rfl
    _ ≤ (3^B*H)*((2*3)*F) := Nat.mul_le_mul_right _ hp
    _ = (3^B*3)*(2*H*F) := by ac_rfl
    _ ≤ (3^B*3)*G := Nat.mul_le_mul_left _ hg

end RiemannR230

#print axioms RiemannR230.clauses_gadget
#print axioms RiemannR230.block_exact
#print axioms RiemannR230.aux_mem
#print axioms RiemannR230.aux_count
#print axioms RiemannR230.fiber_count
#print axioms RiemannR230.weighted_count
#print axioms RiemannR230.affine_exact
#print axioms RiemannR230.probability_step
