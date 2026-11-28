import R229

/-! R229Split: explicit primal-graph scope splitting.
S,L,R are disjoint by construction; every factor has a local scope.
Unary input and output tests can be assigned to the side owning them. -/
namespace RiemannR229Split
abbrev V (S L R : Type) := Sum S (Sum L R)

def merge {S L R Q : Type} (s : S → Q) (l : L → Q) (r : R → Q) :
    V S L R → Q
  | .inl v => s v
  | .inr (.inl v) => l v
  | .inr (.inr v) => r v

def OnLeft {S L R : Type} : V S L R → Prop
  | .inl _ => True
  | .inr (.inl _) => True
  | .inr (.inr _) => False

def OnRight {S L R : Type} : V S L R → Prop
  | .inl _ => True
  | .inr (.inl _) => False
  | .inr (.inr _) => True

def Local {F S L R Q : Type} (scope : F → List (V S L R))
    (holds : F → (V S L R → Q) → Prop) : Prop :=
  ∀ f x y, (∀ v ∈ scope f, x v = y v) → (holds f x ↔ holds f y)

/-- No factor scope contains a left and right vertex: exactly the
condition furnished by separation in the primal graph. -/
def NoCross {F S L R : Type} (scope : F → List (V S L R)) : Prop :=
  ∀ f l r, Sum.inr (Sum.inl l) ∈ scope f →
    Sum.inr (Sum.inr r) ∈ scope f → False

theorem scope_split {F S L R : Type} (scope : F → List (V S L R))
    (h : NoCross scope) (f : F) :
    (∀ v ∈ scope f, OnLeft v) ∨ (∀ v ∈ scope f, OnRight v) := by
  classical
  by_cases he : ∃ l : L, Sum.inr (Sum.inl l) ∈ scope f
  · obtain ⟨l,hl⟩ := he
    left
    intro v hv
    rcases v with v | (v | v)
    · trivial
    · trivial
    · exact h f l v hl hv
  · right
    intro v hv
    rcases v with v | (v | v)
    · trivial
    · exact he ⟨v,hv⟩
    · trivial

noncomputable def side {F S L R : Type} (scope : F → List (V S L R)) (f : F) : Bool := by
  classical
  exact if ∃ l : L, Sum.inr (Sum.inl l) ∈ scope f then true else false

theorem side_left {F S L R : Type} (scope : F → List (V S L R))
    (h : NoCross scope) (f : F) (hf : side scope f = true) :
    ∀ v ∈ scope f, OnLeft v := by
  classical
  have he : ∃ l : L, Sum.inr (Sum.inl l) ∈ scope f := by
    by_cases he : ∃ l : L, Sum.inr (Sum.inl l) ∈ scope f
    · exact he
    · simp [side,he] at hf
  obtain ⟨l,hl⟩ := he
  intro v hv
  rcases v with v | (v | v)
  · trivial
  · trivial
  · exact h f l v hl hv

theorem side_right {F S L R : Type} (scope : F → List (V S L R))
    (f : F) (hf : side scope f = false) :
    ∀ v ∈ scope f, OnRight v := by
  classical
  intro v hv
  rcases v with v | (v | v)
  · trivial
  · have he : ∃ l : L, Sum.inr (Sum.inl l) ∈ scope f := ⟨v,hv⟩
    simp [side,he] at hf
  · trivial

def leftHold {F S L R Q : Type} (scope : F → List (V S L R))
    (holds : F → (V S L R → Q) → Prop) (q : Q)
    (s : S → Q) (l : L → Q) : Prop :=
  ∀ f, side scope f = true → holds f (merge s l (fun _ => q))

def rightHold {F S L R Q : Type} (scope : F → List (V S L R))
    (holds : F → (V S L R → Q) → Prop) (q : Q)
    (s : S → Q) (r : R → Q) : Prop :=
  ∀ f, side scope f = false → holds f (merge s (fun _ => q) r)

/-- Exact conjunction factorization with shared separator values. -/
theorem constraint_split {F S L R Q : Type} (scope : F → List (V S L R))
    (holds : F → (V S L R → Q) → Prop) (hl : Local scope holds)
    (hc : NoCross scope) (q : Q) (s : S → Q) (l : L → Q) (r : R → Q) :
    (∀ f, holds f (merge s l r)) ↔
      leftHold scope holds q s l ∧ rightHold scope holds q s r := by
  have hleft : ∀ f, side scope f = true →
      (holds f (merge s l r) ↔ holds f (merge s l (fun _ => q))) := by
    intro f hf
    apply hl f
    intro v hv
    have h := side_left scope hc f hf v hv
    rcases v with v | (v | v)
    · rfl
    · rfl
    · exact False.elim h
  have hright : ∀ f, side scope f = false →
      (holds f (merge s l r) ↔ holds f (merge s (fun _ => q) r)) := by
    intro f hf
    apply hl f
    intro v hv
    have h := side_right scope f hf v hv
    rcases v with v | (v | v)
    · rfl
    · exact False.elim h
    · rfl
  constructor
  · intro h
    exact ⟨fun f hf => (hleft f hf).mp (h f),fun f hf => (hright f hf).mp (h f)⟩
  · rintro ⟨ha,hb⟩ f
    cases he : side scope f
    · exact (hright f he).mpr (hb f he)
    · exact (hleft f he).mpr (ha f he)

/-- Actual local-factor system with input compatibility checks. Left
and right input tests may both depend on the shared separator values. -/
theorem constrained_accept {A B F S L R Q : Type}
    (scope : F → List (V S L R)) (holds : F → (V S L R → Q) → Prop)
    (hl : Local scope holds) (hc : NoCross scope) (q : Q)
    (ia : A → (S → Q) → (L → Q) → Prop)
    (ib : B → (S → Q) → (R → Q) → Prop) (a : A) (b : B) :
    (∃ s l r, (∀ f, holds f (merge s l r)) ∧ ia a s l ∧ ib b s r) ↔
    RiemannR229.Accept
      (fun a s l => leftHold scope holds q s l ∧ ia a s l)
      (fun b s r => rightHold scope holds q s r ∧ ib b s r) a b := by
  constructor
  · rintro ⟨s,l,r,h,ha,hb⟩
    obtain ⟨h1,h2⟩ := (constraint_split scope holds hl hc q s l r).mp h
    exact ⟨s,l,r,⟨h1,ha⟩,⟨h2,hb⟩⟩
  · rintro ⟨s,l,r,⟨h1,ha⟩,⟨h2,hb⟩⟩
    exact ⟨s,l,r,(constraint_split scope holds hl hc q s l r).mpr ⟨h1,h2⟩,ha,hb⟩

end RiemannR229Split

#print axioms RiemannR229Split.scope_split
#print axioms RiemannR229Split.constraint_split
#print axioms RiemannR229Split.constrained_accept
