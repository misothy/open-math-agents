import Std

/-! R210 — restored semantic cores of historical R158 and R184,
plus a bit-codec lemma for the Erdős 78 compression subgoal.
No polynomial-time machine theorem or matrix rank theorem is claimed here. -/
namespace RiemannR210

def rowOcc {I J : Type} (a : I → J → Prop) (i : I) := ∃ j, a i j
def colOcc {I J : Type} (a : I → J → Prop) (j : J) := ∃ i, a i j

def matching {I J : Type} (a : I → J → Prop) : Prop :=
  (∀ i j j', a i j → a i j' → j = j') ∧
  (∀ j i i', a i j → a i' j → i = i')

def total {I J : Type} (a : I → J → Prop) : Prop :=
  (∀ i, rowOcc a i) ∧ (∀ j, colOcc a j)

def join {I J : Type} (a b : I → J → Prop) : I → J → Prop :=
  fun i j => a i j ∨ b i j

def disjointEdges {I J : Type} (a b : I → J → Prop) : Prop :=
  ∀ i j, a i j → ¬ b i j

def complementary {I J : Type} (a b : I → J → Prop) : Prop :=
  (∀ i, rowOcc a i ↔ ¬ rowOcc b i) ∧
  (∀ j, colOcc a j ↔ ¬ colOcc b j)

/-- R158: on opposite edge sets, partial matchings complete one another
exactly when their occupied row and column signatures are complementary. -/
theorem permutation_completion_iff {I J : Type} (a b : I → J → Prop)
    (ha : matching a) (hb : matching b) (hd : disjointEdges a b) :
    (matching (join a b) ∧ total (join a b)) ↔ complementary a b := by
  classical
  constructor
  · intro h
    constructor
    · intro i
      constructor
      · rintro ⟨j,hj⟩ ⟨j',hj'⟩
        have he := h.1.1 i j j' (Or.inl hj) (Or.inr hj')
        exact hd i j hj (he ▸ hj' : b i j)
      · intro hn
        obtain ⟨j,hj⟩ := h.2.1 i
        rcases hj with hj | hj
        · exact ⟨j,hj⟩
        · exact False.elim (hn ⟨j,hj⟩)
    · intro j
      constructor
      · rintro ⟨i,hi⟩ ⟨i',hi'⟩
        have he := h.1.2 j i i' (Or.inl hi) (Or.inr hi')
        exact hd i j hi (he ▸ hi' : b i j)
      · intro hn
        obtain ⟨i,hi⟩ := h.2.2 j
        rcases hi with hi | hi
        · exact ⟨i,hi⟩
        · exact False.elim (hn ⟨i,hi⟩)
  · intro h
    constructor
    · constructor
      · intro i j j' hj hj'
        rcases hj with hj | hj <;> rcases hj' with hj' | hj'
        · exact ha.1 i j j' hj hj'
        · exact False.elim ((h.1 i).mp ⟨j,hj⟩ ⟨j',hj'⟩)
        · exact False.elim ((h.1 i).mp ⟨j',hj'⟩ ⟨j,hj⟩)
        · exact hb.1 i j j' hj hj'
      · intro j i i' hi hi'
        rcases hi with hi | hi <;> rcases hi' with hi' | hi'
        · exact ha.2 j i i' hi hi'
        · exact False.elim ((h.2 j).mp ⟨i,hi⟩ ⟨i',hi'⟩)
        · exact False.elim ((h.2 j).mp ⟨i',hi'⟩ ⟨i,hi⟩)
        · exact hb.2 j i i' hi hi'
    · constructor
      · intro i
        by_cases hr : rowOcc b i
        · obtain ⟨j,hj⟩ := hr
          exact ⟨j,Or.inr hj⟩
        · obtain ⟨j,hj⟩ := (h.1 i).mpr hr
          exact ⟨j,Or.inl hj⟩
      · intro j
        by_cases hc : colOcc b j
        · obtain ⟨i,hi⟩ := hc
          exact ⟨i,Or.inr hi⟩
        · obtain ⟨i,hi⟩ := (h.2 j).mpr hc
          exact ⟨i,Or.inl hi⟩

/-- R158: two partial matchings with identical signatures have the same
compatible completions, provided each is on the opposite edge set. -/
theorem signature_same_completions {I J : Type} (a a' b : I → J → Prop)
    (ha : matching a) (ha' : matching a') (hb : matching b)
    (hd : disjointEdges a b) (hd' : disjointEdges a' b)
    (hr : ∀ i, rowOcc a i ↔ rowOcc a' i)
    (hc : ∀ j, colOcc a j ↔ colOcc a' j) :
    (matching (join a b) ∧ total (join a b)) ↔
    (matching (join a' b) ∧ total (join a' b)) := by
  rw [permutation_completion_iff a b ha hb hd,
      permutation_completion_iff a' b ha' hb hd']
  constructor
  · intro h
    exact ⟨fun i => (hr i).symm.trans (h.1 i),fun j => (hc j).symm.trans (h.2 j)⟩
  · intro h
    exact ⟨fun i => (hr i).trans (h.1 i),fun j => (hc j).trans (h.2 j)⟩

/-- R158: two rows that share an accepting completion necessarily have
the same signature; this is the all-one-block structure before rank. -/
theorem common_completion_same_signature {I J : Type} (a a' b : I → J → Prop)
    (h : complementary a b) (h' : complementary a' b) :
    (∀ i, rowOcc a i ↔ rowOcc a' i) ∧
    (∀ j, colOcc a j ↔ colOcc a' j) :=
  ⟨fun i => (h.1 i).trans (h'.1 i).symm,fun j => (h.2 j).trans (h'.2 j).symm⟩

-- R184: at a selected block pattern, the three allowed multiplicities
-- are represented by two, one or zero clauses on one auxiliary bit.
def gadget (w : Fin 3) (selected t : Bool) : Bool :=
  if selected then
    if w.val = 0 then t && !t
    else if w.val = 1 then !t else true
  else true

def extCount (w : Fin 3) (selected : Bool) : Nat :=
  (if gadget w selected false then 1 else 0) +
  (if gadget w selected true then 1 else 0)

theorem block_gadget_exact (w : Fin 3) :
    extCount w true = w.val := by
  have hw : w.val = 0 ∨ w.val = 1 ∨ w.val = 2 := by omega
  rcases hw with h | h | h <;> simp [extCount,gadget,h]

theorem inactive_gadget_free (w : Fin 3) :
    extCount w false = 2 := by
  simp [extCount,gadget]

-- Erdős 78 H2: losslessly omit a common coordinate from a vector of
-- evaluations. This does not yet formalize interpolation or polytime.
def restoreColor {A : Type} (b : Bool) (xs : List A) : List (Bool × A) :=
  xs.map (fun a => (b,a))

theorem common_color_roundtrip {A : Type} (b : Bool) (xs : List (Bool × A))
    (h : ∀ x ∈ xs, x.1 = b) :
    restoreColor b (xs.map Prod.snd) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, y.1 = b := by
      intro y hy
      exact h y (by simp [hy])
    rcases x with ⟨c,a⟩
    change c = b at hx
    subst c
    have hh := ih ht
    simp only [List.map_cons,Prod.snd,restoreColor] at hh ⊢
    rw [hh]

theorem codec_budget (s L W P A : Nat) (hs : 1 ≤ s)
    (h : W + 1 + A ≤ L) :
    W + 1 + (s-1)*L + P + A ≤ s*L + P := by
  have he : (s-1)*L + L = s*L := by
    have hh : s-1+1 = s := by omega
    calc
      (s-1)*L + L = (s-1+1)*L := by simp [Nat.add_mul]
      _ = s*L := by rw [hh]
  omega

end RiemannR210

#print axioms RiemannR210.permutation_completion_iff
#print axioms RiemannR210.signature_same_completions
#print axioms RiemannR210.common_completion_same_signature
#print axioms RiemannR210.block_gadget_exact
#print axioms RiemannR210.inactive_gadget_free
#print axioms RiemannR210.common_color_roundtrip
#print axioms RiemannR210.codec_budget
