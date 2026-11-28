import R213

/-! R215: exact width-two boundary for selecting individually RUP units.
The proof is about the actual least unit-propagation closure of R213.
No polynomial-time machine theorem is claimed. -/
namespace RiemannR215
open RiemannR213

def WithUnits (F : CNF) (C : Lit → Prop) : CNF :=
  fun c => F c ∨ ∃ l, C l ∧ c = [l]

def One (p : Lit) : Lit → Prop := fun l => l = p

def WidthTwo (F : CNF) : Prop :=
  ∀ c, F c → (∃ l, c = [l]) ∨ ∃ a b, a ≠ b ∧ c = [a,b]

theorem flip_flip (l : Lit) : flip (flip l) = l := by
  rcases l with ⟨v,b⟩
  cases b <;> rfl

def Edge (F : CNF) (a b : Lit) : Prop :=
  F [flip a,b] ∨ F [b,flip a]

inductive Path (F : CNF) : Lit → Lit → Prop where
  | refl (a : Lit) : Path F a a
  | tail {a b c : Lit} : Path F a b → Edge F b c → Path F a c

theorem path_trans {F : CNF} {a b c : Lit}
    (h : Path F a b) (g : Path F b c) : Path F a c := by
  induction g with
  | refl => exact h
  | tail _ he ih => exact Path.tail ih he

theorem edge_reverse {F : CNF} {a b : Lit} (h : Edge F a b) :
    Edge F (flip b) (flip a) := by
  unfold Edge at h ⊢
  rw [flip_flip]
  exact h.symm

theorem path_reverse {F : CNF} {a b : Lit} (h : Path F a b) :
    Path F (flip b) (flip a) := by
  induction h with
  | refl => exact Path.refl _
  | tail _ he ih =>
    exact path_trans (Path.tail (Path.refl _) (edge_reverse he)) ih

theorem up_mono {F G : CNF} (h : ∀ c, F c → G c) {l : Lit}
    (hu : UP F l) : UP G l := by
  intro K hk
  exact hu K (fun c hc => hk c (h c hc))

theorem conflict_mono {F G : CNF} (h : ∀ c, F c → G c)
    (hc : Conflict F) : Conflict G := by
  obtain ⟨l,hl,hr⟩ := hc
  exact ⟨l,up_mono h hl,up_mono h hr⟩

theorem with_seed {F : CNF} {C : Lit → Prop} {l : Lit} (h : C l) :
    UP (WithUnits F C) l :=
  up_unit (Or.inr ⟨l,h,rfl⟩)

theorem up_edge {F G : CNF} (h : ∀ c, F c → G c)
    {a b : Lit} (he : Edge F a b) (ha : UP G a) : UP G b := by
  have hh : UP G (flip (flip a)) := by rwa [flip_flip]
  rcases he with he | he
  · exact up_binary (h _ he) hh
  · apply up_closed G [b,flip a] (h _ he) b (by simp)
    intro l hl hn
    simp at hl
    rcases hl with hl | hl
    · exact False.elim (hn hl)
    · rw [hl]; exact hh

theorem up_path {F G : CNF} (h : ∀ c, F c → G c)
    {a b : Lit} (hp : Path F a b) (ha : UP G a) : UP G b := by
  induction hp with
  | refl => exact ha
  | tail _ he ih => exact up_edge h he ih

def Reach (F : CNF) (C : Lit → Prop) (l : Lit) : Prop :=
  ∃ a, (F [a] ∨ C a) ∧ Path F a l

theorem reach_closed (F : CNF) (C : Lit → Prop) (hw : WidthTwo F) :
    Closed (WithUnits F C) (Reach F C) := by
  intro c hc l hl h
  rcases hc with hc | ⟨a,ha,he⟩
  · rcases hw c hc with ⟨a,he⟩ | ⟨a,b,hab,he⟩
    · subst c
      have hh : l = a := by simpa using hl
      subst l
      exact ⟨a,Or.inl hc,Path.refl a⟩
    · subst c
      simp at hl
      rcases hl with hl | hl
      · subst l
        obtain ⟨z,hz,hp⟩ := h b (by simp) (Ne.symm hab)
        exact ⟨z,hz,Path.tail hp (Or.inr (by rw [flip_flip]; exact hc))⟩
      · subst l
        obtain ⟨z,hz,hp⟩ := h a (by simp) hab
        exact ⟨z,hz,Path.tail hp (Or.inl (by rw [flip_flip]; exact hc))⟩
  · subst c
    have hh : l = a := by simpa using hl
    subst l
    exact ⟨a,Or.inr ha,Path.refl a⟩

theorem up_iff_reach (F : CNF) (C : Lit → Prop) (hw : WidthTwo F) (l : Lit) :
    UP (WithUnits F C) l ↔ Reach F C l := by
  constructor
  · intro h
    exact h _ (reach_closed F C hw)
  · rintro ⟨a,ha,hp⟩
    apply up_path (F:=F) (fun c hc => Or.inl hc) hp
    rcases ha with ha | ha
    · exact up_unit (Or.inl ha)
    · exact with_seed ha

theorem add_derived_unit {F G : CNF} {p : Lit}
    (hFG : ∀ c, F c → G c) (hp : UP G p)
    (hc : Conflict (WithUnits F (One p))) : Conflict G := by
  have hclosed : Closed (WithUnits F (One p)) (UP G) := by
    intro c hc l hl h
    rcases hc with hc | ⟨a,ha,he⟩
    · exact up_closed G c (hFG c hc) l hl h
    · subst c
      have hh : l = a := by simpa using hl
      rw [hh,ha]
      exact hp
  obtain ⟨l,hl,hr⟩ := hc
  exact ⟨l,hl _ hclosed,hr _ hclosed⟩

/-- A conflicting set of individually RUP units in normalized 2-CNF
always has a conflicting subset of size at most one. -/
theorem misothy_rup_width_two_boundary
    (F : CNF) (C : Lit → Prop) (hw : WidthTwo F)
    (hrup : ∀ p, C p → Conflict (WithUnits F (One (flip p)))) :
    Conflict (WithUnits F C) ↔
      Conflict F ∨ ∃ p, C p ∧ Conflict (WithUnits F (One p)) := by
  constructor
  · rintro ⟨l,hl,hn⟩
    obtain ⟨p,hp,hpl⟩ := (up_iff_reach F C hw l).mp hl
    obtain ⟨q,hq,hqn⟩ := (up_iff_reach F C hw (flip l)).mp hn
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · exact Or.inl ⟨l,up_path (fun _ h => h) hpl (up_unit hp),
        up_path (fun _ h => h) hqn (up_unit hq)⟩
    · right
      refine ⟨q,hq,l,?_,?_⟩
      · exact up_path (fun _ h => Or.inl h) hpl (up_unit (Or.inl hp))
      · exact up_path (fun _ h => Or.inl h) hqn (with_seed (C:=One q) rfl)
    · right
      refine ⟨p,hp,l,?_,?_⟩
      · exact up_path (fun _ h => Or.inl h) hpl (with_seed (C:=One p) rfl)
      · exact up_path (fun _ h => Or.inl h) hqn (up_unit (Or.inl hq))
    · right
      refine ⟨p,hp,?_⟩
      have hrev := path_reverse hqn
      rw [flip_flip] at hrev
      have hnotq : UP (WithUnits F (One p)) (flip q) :=
        up_path (fun _ h => Or.inl h) (path_trans hpl hrev) (with_seed (C:=One p) rfl)
      exact add_derived_unit (fun _ h => Or.inl h) hnotq (hrup q hq)
  · rintro (hc | ⟨p,hp,hc⟩)
    · exact conflict_mono (fun _ h => Or.inl h) hc
    · apply conflict_mono (F:=WithUnits F (One p)) ?_ hc
      intro c h
      rcases h with h | ⟨a,ha,he⟩
      · exact Or.inl h
      · change a = p at ha
        subst a
        exact Or.inr ⟨p,hp,he⟩

end RiemannR215

#print axioms RiemannR215.flip_flip
#print axioms RiemannR215.path_trans
#print axioms RiemannR215.edge_reverse
#print axioms RiemannR215.path_reverse
#print axioms RiemannR215.up_iff_reach
#print axioms RiemannR215.add_derived_unit
#print axioms RiemannR215.misothy_rup_width_two_boundary
