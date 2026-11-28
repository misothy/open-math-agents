import R232

namespace RiemannR233
open RiemannR232
open RiemannR228 (sum indicator indicator_true indicator_false sum_one_coordinate)

inductive Expr (I D K : Type) where
  | constant : K → Expr I D K
  | input : I → (D → K) → Expr I D K
  | plus : Expr I D K → Expr I D K → Expr I D K
  | times : Expr I D K → Expr I D K → Expr I D K

def support {I D K : Type} : Expr I D K → List I
  | .constant _ => []
  | .input i _ => [i]
  | .plus u v => support u ++ support v
  | .times u v => support u ++ support v

def value {I D K : Type} (add mul : K → K → K) (x : I → D) :
    Expr I D K → K
  | .constant a => a
  | .input i f => f (x i)
  | .plus u v => add (value add mul x u) (value add mul x v)
  | .times u v => mul (value add mul x u) (value add mul x v)

theorem value_local {I D K : Type} (add mul : K → K → K) (e : Expr I D K) :
    Local (support e) (fun x => value add mul x e) := by
  induction e with
  | constant a => intro x y h; rfl
  | input i f =>
    intro x y h
    change f (x i) = f (y i)
    rw [h i (by simp [support])]
  | plus u v hu hv =>
    intro x y h
    change add (value add mul x u) (value add mul x v) =
      add (value add mul y u) (value add mul y v)
    have h1 : value add mul x u = value add mul y u :=
      hu x y (fun i hi => h i (List.mem_append_left _ hi))
    have h2 : value add mul x v = value add mul y v :=
      hv x y (fun i hi => h i (List.mem_append_right _ hi))
    rw [h1,h2]
  | times u v hu hv =>
    intro x y h
    change mul (value add mul x u) (value add mul x v) =
      mul (value add mul y u) (value add mul y v)
    have h1 : value add mul x u = value add mul y u :=
      hu x y (fun i hi => h i (List.mem_append_left _ hi))
    have h2 : value add mul x v = value add mul y v :=
      hv x y (fun i hi => h i (List.mem_append_right _ hi))
    rw [h1,h2]

def Agree {I D : Type} (J : List I) (x y : I → D) : Prop :=
  ∀ i ∈ J, x i = y i

def fresh {I D : Type} [DecidableEq I] (U V : List I) (c : Context I D) : List I :=
  (overlap U V).filter (fun i => (c i).isNone)

theorem freeze_agree {I D : Type} [DecidableEq I] (c : Context I D)
    (J : List I) (x y : I → D) (h : Agree J y x) :
    restrict (freeze c J y) x = restrict c x := by
  funext i
  cases hc : c i with
  | some d => simp [restrict,freeze,hc]
  | none =>
    by_cases hi : i ∈ J
    · simp [restrict,freeze,hc,hi,h i hi]
    · simp [restrict,freeze,hc,hi]

theorem fresh_disjoint {I D : Type} [DecidableEq I] (U V : List I)
    (c : Context I D) (y : I → D) (i : I) :
    ¬ (Remaining U (freeze c (fresh U V c) y) i ∧
       Remaining V (freeze c (fresh U V c) y) i) := by
  rintro ⟨⟨hu,he⟩,⟨hv,_⟩⟩
  cases hc : c i with
  | some d => simp [freeze,hc] at he
  | none =>
    have hj : i ∈ fresh U V c := by simp [fresh,overlap,hu,hv,hc]
    simp [freeze,hc,hj] at he

/-- Each key list contains exactly one representative of every restriction
to its listed coordinates. No full-assignment enumeration is required. -/
def KeySpec {I D : Type} (keys : List I → List (I → D)) : Prop :=
  ∀ J x, ∃ y ∈ keys J, Agree J y x ∧
    (∀ t ∈ keys J, Agree J t x → t = y) ∧ (keys J).Nodup

noncomputable def normal {I D K : Type} [DecidableEq I]
    (keys : List I → List (I → D)) (z : K) (add mul : K → K → K) :
    Expr I D K → Context I D → (I → D) → K
  | .constant a, _, _ => a
  | .input i f, c, x => f (restrict c x i)
  | .plus u v, c, x =>
      add (normal keys z add mul u (trim c (support u)) x)
          (normal keys z add mul v (trim c (support v)) x)
  | .times u v, c, x =>
      let J := fresh (support u) (support v) c
      sum z add ((keys J).map (fun y =>
        indicator (fun t => Agree J y t) z
          (mul (normal keys z add mul u (trim (freeze c J y) (support u)) x)
               (normal keys z add mul v (trim (freeze c J y) (support v)) x)) x))

/-- The actual recursively enumerated interpolation sum evaluates to the
restricted original expression at every input point. -/
theorem normal_correct {I D K : Type} [DecidableEq I]
    (keys : List I → List (I → D)) (hk : KeySpec keys)
    (z : K) (add mul : K → K → K)
    (hl : ∀ a, add z a = a) (hr : ∀ a, add a z = a)
    (e : Expr I D K) (c : Context I D) (x : I → D) :
    normal keys z add mul e c x = value add mul (restrict c x) e := by
  induction e generalizing c with
  | constant a => rfl
  | input i f => rfl
  | plus u v hu hv =>
    simp only [normal,value,hu,hv]
    rw [trim_correct (support u) _ (value_local add mul u),
        trim_correct (support v) _ (value_local add mul v)]
  | times u v hu hv =>
    let J := fresh (support u) (support v) c
    let f := fun y : I → D => indicator (fun t => Agree J y t) z
        (mul (normal keys z add mul u (trim (freeze c J y) (support u)) x)
             (normal keys z add mul v (trim (freeze c J y) (support v)) x)) x
    change sum z add ((keys J).map f) = _
    obtain ⟨y,hy,ha,huq,hn⟩ := hk J x
    have he : f y = mul (value add mul (restrict c x) u)
        (value add mul (restrict c x) v) := by
      unfold f
      rw [indicator_true _ _ _ _ ha,hu,hv]
      rw [trim_correct (support u) _ (value_local add mul u),
          trim_correct (support v) _ (value_local add mul v),freeze_agree c J x y ha]
    have hz : ∀ t ∈ keys J, t ≠ y → f t = z := by
      intro t ht hne
      unfold f
      exact indicator_false _ _ _ _ (fun h => hne (huq t ht h))
    exact sum_one_coordinate z add hl hr (keys J) hn y hy f _ he hz

def Domain (I : Type) := I → Prop

def live {I : Type} (A : Domain I) (V : List I) : Domain I :=
  fun i => A i ∧ i ∈ V

def extendDomain {I : Type} (A : Domain I) (O : List I) : Domain I :=
  fun i => A i ∨ i ∈ O

/-- One step of the exact root-to-gate domain invariant. A forgotten
coordinate cannot reappear when descendant support is nested. -/
theorem live_step {I : Type} (A : Domain I) (V U O : List I)
    (h : ∀ i ∈ U, i ∈ V) :
    live (extendDomain (live A V) O) U = live (extendDomain A O) U := by
  funext i
  apply propext
  constructor
  · rintro ⟨ha,hi⟩
    exact ⟨ha.elim (fun h => Or.inl h.1) Or.inr,hi⟩
  · rintro ⟨ha,hi⟩
    exact ⟨ha.elim (fun ha => Or.inl ⟨ha,h i hi⟩) Or.inr,hi⟩

end RiemannR233

#print axioms RiemannR233.value_local
#print axioms RiemannR233.freeze_agree
#print axioms RiemannR233.fresh_disjoint
#print axioms RiemannR233.normal_correct
#print axioms RiemannR233.live_step
