import R202

/-! R208: last-reset partition of deterministic two-state trajectories.
The index and terminal-state semantics are kernel-checkable independently
of the weighted product-state algorithm in the written research note. -/
namespace RiemannR208
open RiemannR202

def IsReset (f : Bool → Bool) : Prop := f false = f true
def IsPermutation (f : Bool → Bool) : Prop := f false ≠ f true

theorem reset_constant (f : Bool → Bool) (h : IsReset f) (b : Bool) :
    f b = f false := by
  cases b
  · rfl
  · exact h.symm

theorem perm_action (f : Bool → Bool) (h : IsPermutation f) (b : Bool) :
    f b = toggle b (f false) := by
  unfold IsPermutation at h
  cases h0 : f false <;> cases h1 : f true <;> cases b <;>
    simp_all [toggle]

theorem run_append (xs ys : List (Bool → Bool)) (b : Bool) :
    run (xs ++ ys) b = run ys (run xs b) := by
  induction xs generalizing b with
  | nil => rfl
  | cons f xs ih => exact ih (f b)

def AllPerm (fs : List (Bool → Bool)) : Prop :=
  ∀ f ∈ fs, IsPermutation f

theorem all_perm_suffix (fs : List (Bool → Bool)) (b : Bool)
    (h : AllPerm fs) : run fs b = toggle b (parity fs) := by
  apply permutation_suffix
  intro f hf b'
  exact perm_action f (h f hf) b'

theorem last_reset_output (pre post : List (Bool → Bool)) (f : Bool → Bool)
    (hr : IsReset f) (hp : AllPerm post) (b : Bool) :
    run (pre ++ f :: post) b = toggle (f false) (parity post) := by
  rw [run_append]
  change run post (f (run pre b)) = _
  rw [reset_constant f hr, all_perm_suffix post _ hp]

theorem last_reset_exists (fs : List (Bool → Bool)) :
    AllPerm fs ∨ ∃ pre f post,
      fs = pre ++ f :: post ∧ IsReset f ∧ AllPerm post := by
  induction fs with
  | nil =>
    left
    intro f hf
    simp at hf
  | cons f fs ih =>
    rcases ih with hp | ⟨pre,g,post,he,hr,ht⟩
    · by_cases h : IsReset f
      · exact Or.inr ⟨[],f,fs,rfl,h,hp⟩
      · left
        intro g hg
        rcases List.mem_cons.mp hg with he | hm
        · rw [he]
          exact h
        · exact hp g hm
    · right
      exact ⟨f :: pre,g,post,by rw [he]; rfl,hr,ht⟩

def lastResetPos : List (Bool → Bool) → Option Nat
  | [] => none
  | f :: fs =>
    match lastResetPos fs with
    | some j => some (j+1)
    | none => if f false = f true then some 0 else none

theorem no_reset_position (fs : List (Bool → Bool)) (hp : AllPerm fs) :
    lastResetPos fs = none := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have hf : IsPermutation f := hp f (by simp)
    have ht : AllPerm fs := by
      intro g hg
      exact hp g (by simp [hg])
    simp [lastResetPos,ih ht,IsPermutation] at hf ⊢
    exact hf

theorem last_reset_position (pre post : List (Bool → Bool)) (f : Bool → Bool)
    (hr : IsReset f) (hp : AllPerm post) :
    lastResetPos (pre ++ f :: post) = some pre.length := by
  induction pre with
  | nil =>
    simp [lastResetPos,no_reset_position post hp,IsReset] at hr ⊢
    exact hr
  | cons g pre ih =>
    change lastResetPos (g :: (pre ++ f :: post)) = some (pre.length+1)
    simp [lastResetPos,ih]

theorem last_reset_position_unique
    (pre post pre' post' : List (Bool → Bool)) (f g : Bool → Bool)
    (he : pre ++ f :: post = pre' ++ g :: post')
    (hr : IsReset f) (hp : AllPerm post)
    (hr' : IsReset g) (hp' : AllPerm post') :
    pre.length = pre'.length := by
  have h := congrArg lastResetPos he
  rw [last_reset_position pre post f hr hp,
      last_reset_position pre' post' g hr' hp'] at h
  exact Option.some.inj h

theorem no_reset_disjoint (pre post : List (Bool → Bool)) (f : Bool → Bool)
    (hr : IsReset f) (hp : AllPerm post) :
    ¬ AllPerm (pre ++ f :: post) := by
  intro h
  have hn := no_reset_position _ h
  rw [last_reset_position pre post f hr hp] at hn
  cases hn

end RiemannR208

#print axioms RiemannR208.reset_constant
#print axioms RiemannR208.perm_action
#print axioms RiemannR208.run_append
#print axioms RiemannR208.all_perm_suffix
#print axioms RiemannR208.last_reset_output
#print axioms RiemannR208.last_reset_exists
#print axioms RiemannR208.no_reset_position
#print axioms RiemannR208.last_reset_position
#print axioms RiemannR208.last_reset_position_unique
#print axioms RiemannR208.no_reset_disjoint
