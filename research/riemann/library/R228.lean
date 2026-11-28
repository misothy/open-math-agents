import R210

/-! R228: original R158 disjoint all-one blocks. The generic rank
certificate uses only zero, addition and the 0/1 basis indicators.
The dimension interpretation over fields is a written linear-algebra
corollary, not an import of Mathlib's rank definition. -/
namespace RiemannR228
open RiemannR210 (matching total join disjointEdges complementary rowOcc colOcc permutation_completion_iff)

abbrev Signature (I J : Type) := (I → Prop) × (J → Prop)
def leftSig {I J : Type} (a : I → J → Prop) : Signature I J :=
  (rowOcc a,colOcc a)
def rightSig {I J : Type} (b : I → J → Prop) : Signature I J :=
  (fun i => ¬ rowOcc b i, fun j => ¬ colOcc b j)

theorem signature_iff {I J : Type} (a b : I → J → Prop) :
    leftSig a = rightSig b ↔ complementary a b := by
  constructor
  · intro h
    exact ⟨fun i => Iff.of_eq (congrFun (congrArg Prod.fst h) i),
      fun j => Iff.of_eq (congrFun (congrArg Prod.snd h) j)⟩
  · intro h
    apply Prod.ext
    · funext i
      exact propext (h.1 i)
    · funext j
      exact propext (h.2 j)

def accept {A B I J : Type} (a : A → I → J → Prop) (b : B → I → J → Prop)
    (x : A) (y : B) : Prop :=
  matching (join (a x) (b y)) ∧ total (join (a x) (b y))

theorem accept_iff {A B I J : Type} (a : A → I → J → Prop) (b : B → I → J → Prop)
    (hd : ∀ x y, disjointEdges (a x) (b y)) (x : A) (y : B) :
    accept a b x y ↔
      matching (a x) ∧ matching (b y) ∧ leftSig (a x) = rightSig (b y) := by
  constructor
  · intro h
    have ha : matching (a x) :=
      ⟨fun i j k hj hk => h.1.1 i j k (Or.inl hj) (Or.inl hk),
       fun j i k hi hk => h.1.2 j i k (Or.inl hi) (Or.inl hk)⟩
    have hb : matching (b y) :=
      ⟨fun i j k hj hk => h.1.1 i j k (Or.inr hj) (Or.inr hk),
       fun j i k hi hk => h.1.2 j i k (Or.inr hi) (Or.inr hk)⟩
    exact ⟨ha,hb,(signature_iff _ _).mpr ((permutation_completion_iff _ _ ha hb (hd x y)).mp h)⟩
  · rintro ⟨ha,hb,hs⟩
    exact (permutation_completion_iff _ _ ha hb (hd x y)).mpr ((signature_iff _ _).mp hs)

def Feasible {A B I J : Type} (a : A → I → J → Prop) (b : B → I → J → Prop)
    (s : Signature I J) : Prop :=
  (∃ x, matching (a x) ∧ leftSig (a x) = s) ∧
  (∃ y, matching (b y) ∧ rightSig (b y) = s)

def Row {A B I J : Type} (a : A → I → J → Prop) (b : B → I → J → Prop)
    (x : A) (s : Signature I J) : Prop :=
  matching (a x) ∧ leftSig (a x) = s ∧ Feasible a b s

def Col {A B I J : Type} (a : A → I → J → Prop) (b : B → I → J → Prop)
    (y : B) (s : Signature I J) : Prop :=
  matching (b y) ∧ rightSig (b y) = s ∧ Feasible a b s

theorem permutation_blocks {A B I J : Type} (a : A → I → J → Prop)
    (b : B → I → J → Prop) (hd : ∀ x y, disjointEdges (a x) (b y))
    (x : A) (y : B) :
    accept a b x y ↔ ∃ s, Row a b x s ∧ Col a b y s := by
  rw [accept_iff a b hd]
  constructor
  · rintro ⟨ha,hb,he⟩
    have hf : Feasible a b (leftSig (a x)) := ⟨⟨x,ha,rfl⟩,⟨y,hb,he.symm⟩⟩
    exact ⟨_,⟨ha,rfl,hf⟩,⟨hb,he.symm,hf⟩⟩
  · rintro ⟨s,⟨ha,he,_⟩,⟨hb,hf,_⟩⟩
    exact ⟨ha,hb,he.trans hf.symm⟩

theorem row_unique {A B I J : Type} {a : A → I → J → Prop}
    {b : B → I → J → Prop} {x : A} {s t : Signature I J}
    (hs : Row a b x s) (ht : Row a b x t) : s = t :=
  hs.2.1.symm.trans ht.2.1

theorem col_unique {A B I J : Type} {a : A → I → J → Prop}
    {b : B → I → J → Prop} {y : B} {s t : Signature I J}
    (hs : Col a b y s) (ht : Col a b y t) : s = t :=
  hs.2.1.symm.trans ht.2.1

theorem representative {A B I J : Type} (a : A → I → J → Prop)
    (b : B → I → J → Prop) (s : Signature I J) (hs : Feasible a b s) :
    (∃ x, Row a b x s) ∧ (∃ y, Col a b y s) := by
  obtain ⟨x,hx,he⟩ := hs.1
  obtain ⟨y,hy,hf⟩ := hs.2
  exact ⟨⟨x,hx,he,hs⟩,⟨y,hy,hf,hs⟩⟩

def sum {K : Type} (z : K) (add : K → K → K) : List K → K
  | [] => z
  | x::xs => add x (sum z add xs)

theorem sum_all_zero {K S : Type} (z : K) (add : K → K → K)
    (hz : add z z = z) (ss : List S) (f : S → K)
    (hf : ∀ s ∈ ss, f s = z) :
    sum z add (ss.map f) = z := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have h1 := hf s (by simp)
    have h2 := ih (fun t ht => hf t (by simp [ht]))
    simp only [List.map_cons,sum,h1,h2,hz]

/-- A combination of disjoint 0/1 indicator rows evaluated at a
representative of one signature returns that signature's coefficient. -/
theorem sum_one_coordinate {K S : Type} (z : K) (add : K → K → K)
    (hl : ∀ x, add z x = x) (hr : ∀ x, add x z = x)
    (ss : List S) (hn : ss.Nodup) (s : S) (hs : s ∈ ss)
    (f : S → K) (c : K) (hc : f s = c)
    (hf : ∀ t ∈ ss, t ≠ s → f t = z) :
    sum z add (ss.map f) = c := by
  induction ss with
  | nil => simp at hs
  | cons t ts ih =>
    obtain ⟨hnt,hnts⟩ := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hs with he | hm
    · subst t
      have hh := sum_all_zero z add (hl z) ts f
        (fun u hu => hf u (List.mem_cons_of_mem _ hu)
          (fun he => hnt (he ▸ hu)))
      simp only [List.map_cons,sum,hc,hh,hr]
    · have hne : t ≠ s := fun he => hnt (he ▸ hm)
      have hh := ih hnts hm (fun u hu => hf u (List.mem_cons_of_mem _ hu))
      simp only [List.map_cons,sum,hf t (by simp) hne,hh,hl]

noncomputable def indicator {S K : Type} (p : S → Prop) (z o : K) : S → K := by
  classical
  exact fun s => if p s then o else z

theorem indicator_true {S K : Type} (p : S → Prop) (z o : K) (s : S)
    (h : p s) : indicator p z o s = o := by
  classical
  simp [indicator,h]

theorem indicator_false {S K : Type} (p : S → Prop) (z o : K) (s : S)
    (h : ¬ p s) : indicator p z o s = z := by
  classical
  simp [indicator,h]

/-- Each row is zero or one of the feasible signature rows, and every
feasible signature row occurs. No choice of field enters this result. -/
theorem row_basis {A B I J K : Type} (a : A → I → J → Prop)
    (b : B → I → J → Prop) (hd : ∀ x y, disjointEdges (a x) (b y))
    (z o : K) :
    (∀ x, (∀ y, indicator (accept a b x) z o y = z) ∨
      ∃ s, Feasible a b s ∧
        ∀ y, indicator (accept a b x) z o y =
          indicator (fun y => Col a b y s) z o y) ∧
    (∀ s, Feasible a b s → ∃ x, ∀ y,
      indicator (accept a b x) z o y = indicator (fun y => Col a b y s) z o y) := by
  classical
  have he : ∀ x s, Row a b x s → ∀ y, accept a b x y ↔ Col a b y s := by
    intro x s hx y
    rw [permutation_blocks a b hd]
    constructor
    · rintro ⟨t,ht,hy⟩
      have h := row_unique ht hx
      exact h ▸ hy
    · intro hy
      exact ⟨s,hx,hy⟩
  have hv : ∀ x s, Row a b x s → ∀ y,
      indicator (accept a b x) z o y = indicator (fun y => Col a b y s) z o y := by
    intro x s hx y
    by_cases h : accept a b x y
    · rw [indicator_true _ _ _ _ h,indicator_true (fun y => Col a b y s) z o y ((he x s hx y).mp h)]
    · rw [indicator_false _ _ _ _ h,indicator_false (fun y => Col a b y s) z o y (fun hc => h ((he x s hx y).mpr hc))]
  constructor
  · intro x
    by_cases h : ∃ s, Row a b x s
    · obtain ⟨s,hs⟩ := h
      exact Or.inr ⟨s,hs.2.2,hv x s hs⟩
    · left
      intro y
      apply indicator_false
      intro hy
      obtain ⟨s,hs,_⟩ := (permutation_blocks a b hd x y).mp hy
      exact h ⟨s,hs⟩
  · intro s hs
    obtain ⟨x,hx⟩ := (representative a b s hs).1
    exact ⟨x,hv x s hx⟩

/-- Exact independence certificate for the signature rows: any
zero combination has every listed coefficient zero. Multiplication by
a 0/1 indicator is represented by selecting the coefficient or zero. -/
theorem independent_blocks {A B I J K : Type} (a : A → I → J → Prop)
    (b : B → I → J → Prop) (z : K) (add : K → K → K)
    (hl : ∀ x, add z x = x) (hr : ∀ x, add x z = x)
    (ss : List (Signature I J)) (hn : ss.Nodup)
    (hf : ∀ s ∈ ss, Feasible a b s) (c : Signature I J → K)
    (h : ∀ y, sum z add (ss.map (fun s => indicator (fun y => Col a b y s) z (c s) y)) = z) :
    ∀ s ∈ ss, c s = z := by
  intro s hs
  obtain ⟨y,hy⟩ := (representative a b s (hf s hs)).2
  have he := sum_one_coordinate z add hl hr ss hn s hs
    (fun t => indicator (fun y => Col a b y t) z (c t) y) (c s)
    (indicator_true _ _ _ _ hy)
    (fun t _ hne => indicator_false _ _ _ _ (fun ht => hne (col_unique ht hy)))
  exact he.symm.trans (h y)

/-- One-way label protocol; Bob compares with his matching signature.
None is the zero-row symbol. Labels can be encoded in ceil(log2(r+1))
bits for a finite enumeration of r feasible signatures. -/
noncomputable def message {A B I J : Type} (a : A → I → J → Prop)
    (b : B → I → J → Prop) (x : A) : Option (Signature I J) := by
  classical
  exact if h : ∃ s, Row a b x s then some (Classical.choose h) else none

theorem message_iff {A B I J : Type} (a : A → I → J → Prop)
    (b : B → I → J → Prop) (x : A) (s : Signature I J) :
    message a b x = some s ↔ Row a b x s := by
  classical
  unfold message
  by_cases h : ∃ t, Row a b x t
  · rw [dif_pos h]
    constructor
    · intro he
      have he' := Option.some.inj he
      exact he' ▸ Classical.choose_spec h
    · intro hs
      exact congrArg some (row_unique (Classical.choose_spec h) hs)
  · rw [dif_neg h]
    constructor
    · intro he; contradiction
    · intro hs; exact False.elim (h ⟨s,hs⟩)

theorem protocol_correct {A B I J : Type} (a : A → I → J → Prop)
    (b : B → I → J → Prop) (hd : ∀ x y, disjointEdges (a x) (b y))
    (x : A) (y : B) :
    accept a b x y ↔ ∃ s, message a b x = some s ∧ Col a b y s := by
  simp only [message_iff]
  exact permutation_blocks a b hd x y

end RiemannR228

#print axioms RiemannR228.signature_iff
#print axioms RiemannR228.accept_iff
#print axioms RiemannR228.permutation_blocks
#print axioms RiemannR228.representative
#print axioms RiemannR228.row_basis
#print axioms RiemannR228.independent_blocks
#print axioms RiemannR228.protocol_correct
