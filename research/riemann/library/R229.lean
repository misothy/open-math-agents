import R228

/-! R229: separator factorization with unique witnesses and
the more general rectangle-cover obstruction without uniqueness.
No graph separator or finite-field dimension library is assumed. -/
namespace RiemannR229

def Accept {A B S L R : Type} (left : A → S → L → Prop)
    (right : B → S → R → Prop) (a : A) (b : B) : Prop :=
  ∃ s l r, left a s l ∧ right b s r

def LeftOK {A S L : Type} (left : A → S → L → Prop) (a : A) (s : S) :=
  ∃ l, left a s l
def RightOK {B S R : Type} (right : B → S → R → Prop) (b : B) (s : S) :=
  ∃ r, right b s r

theorem separator_rectangles {A B S L R : Type}
    (left : A → S → L → Prop) (right : B → S → R → Prop)
    (a : A) (b : B) :
    Accept left right a b ↔ ∃ s, LeftOK left a s ∧ RightOK right b s := by
  constructor
  · rintro ⟨s,l,r,hl,hr⟩
    exact ⟨s,⟨l,hl⟩,⟨r,hr⟩⟩
  · rintro ⟨s,⟨l,hl⟩,⟨r,hr⟩⟩
    exact ⟨s,l,r,hl,hr⟩

def UniqueWitness {A B S L R : Type} (left : A → S → L → Prop)
    (right : B → S → R → Prop) : Prop :=
  ∀ a b s t l l' r r', left a s l → right b s r →
    left a t l' → right b t r' → s = t ∧ l = l' ∧ r = r'

theorem unique_rectangles {A B S L R : Type}
    (left : A → S → L → Prop) (right : B → S → R → Prop)
    (hu : UniqueWitness left right) (a : A) (b : B) (s t : S)
    (hs : LeftOK left a s ∧ RightOK right b s)
    (ht : LeftOK left a t ∧ RightOK right b t) : s = t := by
  obtain ⟨⟨l,hl⟩,⟨r,hr⟩⟩ := hs
  obtain ⟨⟨l',hl'⟩,⟨r',hr'⟩⟩ := ht
  exact (hu a b s t l l' r r' hl hr hl' hr').1

open RiemannR228 (sum indicator indicator_true indicator_false sum_all_zero sum_one_coordinate)

theorem separator_indicator_sum {A B S L R K : Type}
    (left : A → S → L → Prop) (right : B → S → R → Prop)
    (hu : UniqueWitness left right) (ss : List S)
    (hn : ss.Nodup) (hc : ∀ s, s ∈ ss)
    (z o : K) (add : K → K → K)
    (hl : ∀ x, add z x = x) (hr : ∀ x, add x z = x)
    (a : A) (b : B) :
    sum z add (ss.map (fun s => indicator (fun s => LeftOK left a s ∧ RightOK right b s) z o s)) =
      indicator (fun b => Accept left right a b) z o b := by
  classical
  by_cases h : Accept left right a b
  · obtain ⟨s,hs⟩ := (separator_rectangles left right a b).mp h
    rw [indicator_true _ _ _ _ h]
    exact sum_one_coordinate z add hl hr ss hn s (hc s)
      (indicator (fun s => LeftOK left a s ∧ RightOK right b s) z o) o
      (indicator_true _ _ _ _ hs)
      (fun t _ hne => indicator_false _ _ _ _ (fun ht =>
        hne (unique_rectangles left right hu a b t s ht hs)))
  · rw [indicator_false _ _ _ _ h]
    exact sum_all_zero z add (hl z) ss _
      (fun s _ => indicator_false _ _ _ _ (fun hs =>
        h ((separator_rectangles left right a b).mpr ⟨s,hs⟩)))

/-- A fooling set must use distinct separator labels even when
accepting inputs have many witnesses. -/
theorem fooling_injection {A B S L R T : Type}
    (left : A → S → L → Prop) (right : B → S → R → Prop)
    (a : T → A) (b : T → B)
    (ha : ∀ t, Accept left right (a t) (b t))
    (hf : ∀ t u, t ≠ u → ¬ Accept left right (a t) (b u) ∨
      ¬ Accept left right (a u) (b t)) :
    ∃ label : T → S, (∀ t, LeftOK left (a t) (label t) ∧ RightOK right (b t) (label t)) ∧
      (∀ t u, label t = label u → t = u) := by
  classical
  let label := fun t => Classical.choose ((separator_rectangles left right (a t) (b t)).mp (ha t))
  have hs : ∀ t, LeftOK left (a t) (label t) ∧ RightOK right (b t) (label t) :=
    fun t => Classical.choose_spec ((separator_rectangles left right (a t) (b t)).mp (ha t))
  refine ⟨label,hs,?_⟩
  intro t u he
  by_cases h : t = u
  · exact h
  · have h1 : Accept left right (a t) (b u) :=
      (separator_rectangles left right _ _).mpr ⟨label t,(hs t).1,he.symm ▸ (hs u).2⟩
    have h2 : Accept left right (a u) (b t) :=
      (separator_rectangles left right _ _).mpr ⟨label u,(hs u).1,he ▸ (hs t).2⟩
    rcases hf t u h with hn | hn
    · exact False.elim (hn h1)
    · exact False.elim (hn h2)

/-- Direct link to R158: every feasible signature requires a distinct
separator label in any sound and complete split witness encoding. -/
theorem permutation_separator_injection {A B I J S L R : Type}
    (a : A → I → J → Prop) (b : B → I → J → Prop)
    (hd : ∀ x y, RiemannR210.disjointEdges (a x) (b y))
    (left : A → S → L → Prop) (right : B → S → R → Prop)
    (correct : ∀ x y, Accept left right x y ↔ RiemannR228.accept a b x y) :
    ∃ label : {s : RiemannR228.Signature I J // RiemannR228.Feasible a b s} → S,
      ∀ t u, label t = label u → t = u := by
  classical
  let T := {s : RiemannR228.Signature I J // RiemannR228.Feasible a b s}
  let x : T → A := fun s => Classical.choose (RiemannR228.representative a b s.val s.property).1
  let y : T → B := fun s => Classical.choose (RiemannR228.representative a b s.val s.property).2
  have hx : ∀ s : T, RiemannR228.Row a b (x s) s.val :=
    fun s => Classical.choose_spec (RiemannR228.representative a b s.val s.property).1
  have hy : ∀ s : T, RiemannR228.Col a b (y s) s.val :=
    fun s => Classical.choose_spec (RiemannR228.representative a b s.val s.property).2
  have he : ∀ s : T, Accept left right (x s) (y s) := by
    intro s
    exact (correct _ _).mpr ((RiemannR228.permutation_blocks a b hd _ _).mpr ⟨s.val,hx s,hy s⟩)
  have hf : ∀ t u : T, t ≠ u → ¬ Accept left right (x t) (y u) ∨
      ¬ Accept left right (x u) (y t) := by
    intro t u hn
    left
    intro h
    obtain ⟨s,hs,ht⟩ := (RiemannR228.permutation_blocks a b hd _ _).mp ((correct _ _).mp h)
    have h1 := RiemannR228.row_unique (hx t) hs
    have h2 := RiemannR228.col_unique ht (hy u)
    exact hn (Subtype.ext (h1.trans h2))
  obtain ⟨label,_,hinj⟩ := fooling_injection left right x y he hf
  exact ⟨label,hinj⟩

end RiemannR229

#print axioms RiemannR229.separator_rectangles
#print axioms RiemannR229.unique_rectangles
#print axioms RiemannR229.separator_indicator_sum
#print axioms RiemannR229.fooling_injection
#print axioms RiemannR229.permutation_separator_injection
