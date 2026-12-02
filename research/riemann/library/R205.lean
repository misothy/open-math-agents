import R202

/-! Misothy–R205: exact universal rigidity criterion.
The hypotheses explicitly describe the translation action; the orbit count
and finite dimension formula are separate written proofs. -/
namespace RiemannR205

open RiemannR202

def zeroVec {I : Type} : I → Bool := fun _ => false
def xorVec {I : Type} (x d : I → Bool) : I → Bool :=
  fun i => toggle (x i) (d i)

theorem xor_involution {I : Type} (x d : I → Bool) :
    xorVec (xorVec x d) d = x := by
  funext i
  change toggle (toggle (x i) (d i)) (d i) = x i
  cases x i <;> cases d i <;> rfl

theorem xor_swap {I : Type} (x y : I → Bool) :
    xorVec x (xorVec x y) = y := by
  funext i
  change toggle (x i) (toggle (x i) (y i)) = y i
  cases x i <;> cases y i <;> rfl

theorem xor_self {I : Type} (x : I → Bool) :
    xorVec x x = zeroVec := by
  funext i
  change toggle (x i) (x i) = false
  cases x i <;> rfl

theorem xor_fixed {I : Type} (x d : I → Bool)
    (h : xorVec x d = x) : d = zeroVec := by
  funext i
  have hi : toggle (x i) (d i) = x i := congrFun h i
  change d i = false
  cases hx : x i <;> cases hd : d i <;> simp_all [toggle]

def preserves {I J : Type} (F : (I → Bool) → (J → Bool) → Prop)
    (G : (I → Bool) → Prop) (d : I → Bool) (e : J → Bool) : Prop :=
  ∀ x z, (G x ∧ F x z) ↔ (G (xorVec x d) ∧ F (xorVec x d) (xorVec z e))

def universalRigid {I J : Type} (F : (I → Bool) → (J → Bool) → Prop) : Prop :=
  ∀ (G : (I → Bool) → Prop) (d : I → Bool) (e : J → Bool),
    (∃ x, G x) → preserves F G d e → d = zeroVec ∧ e = zeroVec

def orbitSeparated {I J : Type} (F : (I → Bool) → (J → Bool) → Prop) : Prop :=
  ∀ x y e, (∀ z, F x z ↔ F y (xorVec z e)) → x = y ∧ e = zeroVec

theorem pair_swap {I : Type} (x y : I → Bool) :
    xorVec y (xorVec x y) = x := by
  have h := xor_involution x (xorVec x y)
  rw [xor_swap x y] at h
  exact h

theorem reverse_fiber {I J : Type} (F : (I → Bool) → (J → Bool) → Prop)
    (x y : I → Bool) (e : J → Bool)
    (h : ∀ z, F x z ↔ F y (xorVec z e)) (z : J → Bool) :
    F y z ↔ F x (xorVec z e) := by
  have hh := h (xorVec z e)
  rw [xor_involution] at hh
  exact hh.symm

-- The exact universal criterion: individual fibres are aperiodic
-- and distinct fibres lie in distinct translation orbits.
theorem misothy_universal_rigidity_iff {I J : Type}
    (F : (I → Bool) → (J → Bool) → Prop)
    (hn : ∀ x, ∃ z, F x z) :
    universalRigid F ↔ orbitSeparated F := by
  constructor
  · intro hu x y e hxy
    let d := xorVec x y
    have hx : xorVec x d = y := xor_swap x y
    have hy : xorVec y d = x := pair_swap x y
    have hp : preserves F (fun w => w = x ∨ w = y) d e := by
      intro w z
      change ((w = x ∨ w = y) ∧ F w z) ↔
        ((xorVec w d = x ∨ xorVec w d = y) ∧ F (xorVec w d) (xorVec z e))
      constructor
      · rintro ⟨hw,hf⟩
        rcases hw with hw | hw
        · rw [hw] at hf
          rw [hw,hx]
          exact ⟨Or.inr rfl,(hxy z).mp hf⟩
        · rw [hw] at hf
          rw [hw,hy]
          exact ⟨Or.inl rfl,(reverse_fiber F x y e hxy z).mp hf⟩
      · rintro ⟨hw,hf⟩
        rcases hw with hw | hw
        · have hh := congrArg (fun v => xorVec v d) hw
          change xorVec (xorVec w d) d = xorVec x d at hh
          rw [xor_involution,hx] at hh
          rw [hw] at hf
          exact ⟨Or.inr hh,by rw [hh]; exact (reverse_fiber F x y e hxy z).mpr hf⟩
        · have hh := congrArg (fun v => xorVec v d) hw
          change xorVec (xorVec w d) d = xorVec y d at hh
          rw [xor_involution,hy] at hh
          rw [hw] at hf
          exact ⟨Or.inl hh,by rw [hh]; exact (hxy z).mpr hf⟩
    obtain ⟨hd,he⟩ := hu (fun w => w = x ∨ w = y) d e
      ⟨x,Or.inl rfl⟩ hp
    have hzero : xorVec x zeroVec = x := by
      funext i
      change toggle (x i) false = x i
      cases x i <;> rfl
    rw [hd,hzero] at hx
    exact ⟨hx,he⟩
  · intro ho G d e hG hp
    obtain ⟨x,hx⟩ := hG
    obtain ⟨z,hz⟩ := hn x
    have hy := ((hp x z).mp ⟨hx,hz⟩).1
    have hf : ∀ z, F x z ↔ F (xorVec x d) (xorVec z e) := by
      intro z
      constructor
      · intro hz
        exact ((hp x z).mp ⟨hx,hz⟩).2
      · intro hz
        exact ((hp x z).mpr ⟨hy,hz⟩).2
    obtain ⟨heq,he⟩ := ho x (xorVec x d) e hf
    exact ⟨xor_fixed x d heq.symm,he⟩

end RiemannR205

#print axioms RiemannR205.xor_involution
#print axioms RiemannR205.xor_swap
#print axioms RiemannR205.xor_self
#print axioms RiemannR205.xor_fixed
#print axioms RiemannR205.pair_swap
#print axioms RiemannR205.reverse_fiber
#print axioms RiemannR205.misothy_universal_rigidity_iff
