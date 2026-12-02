import Std

/-! R211 — H2 compression coverage with an explicit recovery interface,
and the original R129 fallback semantic equivalence.
Interpolation and machine-level runtime are not assumed as axioms;
they remain explicit unproved hypotheses of the generic codec theorem. -/
namespace RiemannR211

def restore {A : Type} (b : Bool) (xs : List A) : List (Bool × A) :=
  xs.map (fun x => (b,x))

theorem restore_map {A : Type} (b : Bool) (xs : List (Bool × A))
    (h : ∀ x ∈ xs, x.1 = b) :
    restore b (xs.map Prod.snd) = xs := by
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
    simp only [List.map_cons,Prod.snd,restore] at hh ⊢
    rw [hh]

structure Code (W A Pad : Type) where
  witness : W
  color : Bool
  values : List A
  padding : Pad

def compress {W P A Pad : Type}
    (eval : W → P → List (Bool × A)) (w : W) (b : Bool)
    (seed : P × Pad) : Code W A Pad :=
  ⟨w,b,(eval w seed.1).map Prod.snd,seed.2⟩

def expand {W P A Pad : Type}
    (recover : W → List (Bool × A) → P) (c : Code W A Pad) : P × Pad :=
  (recover c.witness (restore c.color c.values),c.padding)

/-- H2: whenever evaluations at the chosen witness uniquely recover the
polynomial, a monochromatic witness compresses the entire seed exactly,
including all unused seed bits. -/
theorem homogeneous_seed_roundtrip {W P A Pad : Type}
    (eval : W → P → List (Bool × A)) (recover : W → List (Bool × A) → P)
    (w : W) (b : Bool) (seed : P × Pad)
    (hrec : recover w (eval w seed.1) = seed.1)
    (hmono : ∀ x ∈ eval w seed.1, x.1 = b) :
    expand recover (compress eval w b seed) = seed := by
  rcases seed with ⟨p,pad⟩
  change (recover w (restore b ((eval w p).map Prod.snd)),pad) = (p,pad)
  rw [restore_map b (eval w p) hmono,hrec]

/-- Every bad seed with a valid recovery witness is in the range of
the same, witness-independent decoder. -/
theorem bad_seed_range_coverage {W P A Pad : Type}
    (eval : W → P → List (Bool × A)) (recover : W → List (Bool × A) → P)
    (bad : P × Pad → Prop)
    (h : ∀ seed, bad seed → ∃ w b,
      recover w (eval w seed.1) = seed.1 ∧
      ∀ x ∈ eval w seed.1, x.1 = b) :
    ∀ seed, bad seed → ∃ c : Code W A Pad, expand recover c = seed := by
  intro seed hs
  obtain ⟨w,b,hr,hm⟩ := h seed hs
  exact ⟨compress eval w b seed,homogeneous_seed_roundtrip eval recover w b seed hr hm⟩

theorem outside_range_good {W P A Pad : Type}
    (eval : W → P → List (Bool × A)) (recover : W → List (Bool × A) → P)
    (bad : P × Pad → Prop)
    (h : ∀ seed, bad seed → ∃ w b,
      recover w (eval w seed.1) = seed.1 ∧
      ∀ x ∈ eval w seed.1, x.1 = b)
    (seed : P × Pad)
    (hout : ∀ c : Code W A Pad, expand recover c ≠ seed) : ¬ bad seed := by
  intro hb
  obtain ⟨c,hc⟩ := bad_seed_range_coverage eval recover bad h seed hb
  exact hout c hc

/-- R210 parameter choice: saved monochromatic bits cover the vertex
labels, color bit and required stretch. -/
theorem ramsey_saving_budget (k : Nat) (hk : 2 ≤ k) :
    10*(k+1) + 8*(k*k) + 1 ≤ 32*(k*k)-4*k := by
  have hh : 2*k ≤ k*k := Nat.mul_le_mul_right k hk
  omega

-- R129: the original fallback gadget, at the predicate level.
def fallbackModel {A : Type} (G : A → Prop) (w : A) (p : Bool × A) : Prop :=
  if p.1 then p.2 = w else G p.2

theorem fallback_unique_iff {A : Type} (G : A → Prop) (w : A) :
    (∀ p, fallbackModel G w p → p = (true,w)) ↔ ∀ x, ¬ G x := by
  constructor
  · intro h x hx
    have hm : fallbackModel G w (false,x) := hx
    have he := congrArg Prod.fst (h (false,x) hm)
    cases he
  · intro h p hp
    rcases p with ⟨b,x⟩
    cases b
    · exact False.elim (h x hp)
    · have he : x = w := hp
      rw [he]

theorem fallback_exists {A : Type} (G : A → Prop) (w : A) :
    fallbackModel G w (true,w) := rfl

theorem blocked_fallback_restriction {A : Type} (G : A → Prop) (w x : A) :
    (fallbackModel G w (false,x) ∧ (false,x) ≠ (true,w)) ↔ G x := by
  simp [fallbackModel]

end RiemannR211

#print axioms RiemannR211.restore_map
#print axioms RiemannR211.homogeneous_seed_roundtrip
#print axioms RiemannR211.bad_seed_range_coverage
#print axioms RiemannR211.outside_range_good
#print axioms RiemannR211.ramsey_saving_budget
#print axioms RiemannR211.fallback_unique_iff
#print axioms RiemannR211.fallback_exists
#print axioms RiemannR211.blocked_fallback_restriction
