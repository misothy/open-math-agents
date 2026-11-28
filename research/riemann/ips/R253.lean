import Mathlib
namespace RiemannR253
variable {R : Type} [CommRing R]

inductive Op (R : Type) where
  | base : Nat → Op R
  | hole : Nat → Op R
  | const : R → Op R
  | add : Nat → Nat → Op R
  | sub : Nat → Nat → Op R
  | mul : Nat → Nat → Op R

def push (v : R) (s : Nat → R) : Nat → R
  | 0 => v
  | n+1 => s n

def val (x y s : Nat → R) : Op R → R
  | .base i => x i
  | .hole i => y i
  | .const c => c
  | .add i j => s i + s j
  | .sub i j => s i - s j
  | .mul i j => s i * s j

def delta (z A B D : Nat → R) : Op R → R
  | .base _ => 0
  | .hole i => z i
  | .const _ => 0
  | .add i j => D i + D j
  | .sub i j => D i - D j
  | .mul i j => A i * D j + D i * B j

structure State (R : Type) where
  hi : Nat → R
  lo : Nat → R
  diff : Nat → R

def step (x f z : Nat → R) (s : State R) (o : Op R) : State R :=
  ⟨push (val x f s.hi o) s.hi,
   push (val x (fun _ => 0) s.lo o) s.lo,
   push (delta z s.hi s.lo s.diff o) s.diff⟩

def run (x f z : Nat → R) (ops : List (Op R)) (s : State R) : State R :=
  ops.foldl (step x f z) s

def initial : State R := ⟨fun _ => 0,fun _ => 0,fun _ => 0⟩

theorem delta_at_axioms (x f A B D : Nat → R)
    (h : ∀ i, D i = A i - B i) (o : Op R) :
    delta f A B D o = val x f A o - val x (fun _ => 0) B o := by
  cases o <;> simp [delta,val,h] <;> ring

theorem step_correct (x f : Nat → R) (s : State R)
    (h : ∀ i, s.diff i = s.hi i - s.lo i) (o : Op R) :
    ∀ i, (step x f f s o).diff i =
      (step x f f s o).hi i - (step x f f s o).lo i := by
  intro i
  cases i with
  | zero => exact delta_at_axioms x f _ _ _ h o
  | succ i => exact h i

theorem run_correct (x f : Nat → R) (ops : List (Op R)) (s : State R)
    (h : ∀ i, s.diff i = s.hi i - s.lo i) :
    ∀ i, (run x f f ops s).diff i =
      (run x f f ops s).hi i - (run x f f ops s).lo i := by
  induction ops generalizing s with
  | nil => exact h
  | cons o os ih =>
    exact ih (step x f f s o) (step_correct x f s h o)

theorem endpoints_independent (x f z z' : Nat → R) (ops : List (Op R))
    (s t : State R) (hA : s.hi=t.hi) (hB : s.lo=t.lo) :
    (run x f z ops s).hi = (run x f z' ops t).hi ∧
    (run x f z ops s).lo = (run x f z' ops t).lo := by
  induction ops generalizing s t with
  | nil => exact ⟨hA,hB⟩
  | cons o os ih =>
    apply ih
    · simp [step,hA]
    · simp [step,hB]

theorem run_linear (x f z z' : Nat → R) (a b : R) (ops : List (Op R))
    (s t u : State R)
    (hAt : s.hi=t.hi) (hAu : s.hi=u.hi)
    (hBt : s.lo=t.lo) (hBu : s.lo=u.lo)
    (hD : ∀ i, s.diff i = a*t.diff i+b*u.diff i) :
    ∀ i, (run x f (fun j => a*z j+b*z' j) ops s).diff i =
      a*(run x f z ops t).diff i+b*(run x f z' ops u).diff i := by
  induction ops generalizing s t u with
  | nil => exact hD
  | cons o os ih =>
    apply ih
    · simp [step,hAt]
    · simp [step,hAu]
    · simp [step,hBt]
    · simp [step,hBu]
    · intro i
      cases i with
      | zero =>
        change delta (fun j => a*z j+b*z' j) s.hi s.lo s.diff o =
          a*delta z t.hi t.lo t.diff o+b*delta z' u.hi u.lo u.diff o
        have hUt : u.hi = t.hi := hAu.symm.trans hAt
        have hVt : u.lo = t.lo := hBu.symm.trans hBt
        cases o <;> simp [delta,hAt,hBt,hUt,hVt,hD] <;> ring
      | succ i => exact hD i

theorem run_zero (x f : Nat → R) (ops : List (Op R)) (s : State R)
    (h : ∀ i, s.diff i=0) :
    ∀ i, (run x f (fun _ => 0) ops s).diff i=0 := by
  induction ops generalizing s with
  | nil => exact h
  | cons o os ih =>
    apply ih
    intro i
    cases i with
    | zero => change delta (fun _ => 0) s.hi s.lo s.diff o=0
              cases o <;> simp [delta,h]
    | succ i => exact h i

/-- This statement works in the formal polynomial ring, not only on
Boolean assignments. Endpoints are independent of new holes. -/
theorem linear_certificate (x f : Nat → R) (ops : List (Op R)) (i : Nat)
    (h1 : (run x f f ops initial).hi i=1)
    (h0 : (run x f f ops initial).lo i=0) :
    (run x f f ops initial).diff i=1 ∧
    (run x f (fun _ => 0) ops initial).diff i=0 ∧
    ∀ (z z' : Nat → R) (a b : R),
      (run x f (fun j => a*z j+b*z' j) ops initial).diff i =
        a*(run x f z ops initial).diff i+b*(run x f z' ops initial).diff i := by
  refine ⟨?_,?_,?_⟩
  · have h := run_correct x f ops initial (fun _ => by simp [initial]) i
    rw [h1,h0,sub_zero] at h
    exact h
  · exact run_zero x f ops initial (fun _ => rfl) i
  · intro z z' a b
    exact run_linear x f z z' a b ops initial initial initial rfl rfl rfl rfl
      (fun _ => by simp [initial]) i

def sourceCost : Op R → Nat
  | .base _ | .hole _ | .const _ => 0
  | .add _ _ | .sub _ _ | .mul _ _ => 1

def emittedCost : Op R → Nat
  | .base _ | .hole _ | .const _ => 0
  | .add _ _ | .sub _ _ => 3
  | .mul _ _ => 5

theorem linearization_cost (ops : List (Op R)) :
    (ops.map emittedCost).sum ≤ 5 * (ops.map sourceCost).sum := by
  induction ops with
  | nil => simp
  | cons o os ih =>
    cases o <;> simp [emittedCost,sourceCost] at * <;> omega

end RiemannR253
#print axioms RiemannR253.delta_at_axioms
#print axioms RiemannR253.step_correct
#print axioms RiemannR253.run_correct
#print axioms RiemannR253.endpoints_independent
#print axioms RiemannR253.run_linear
#print axioms RiemannR253.run_zero
#print axioms RiemannR253.linear_certificate
#print axioms RiemannR253.linearization_cost
