import Std

/-! R222: finite priority-list oracle, adaptive transcript stability,
and exact integer-scaled minimax bound. Priority lists are exhaustive
finite enumerations of the query's admissible tuples in priority order. -/
namespace RiemannR222

abbrev Answer (U : Type) := Option (List U)
abbrev Policy (U : Type) := List (Answer U) → List (List U)

def valid {U : Type} (W : U → Bool) : List U → Bool
  | [] => true
  | x :: xs => W x && valid W xs

def choose {U : Type} (W : U → Bool) : List (List U) → Answer U
  | [] => none
  | x :: xs => if valid W x then some x else choose W xs

def Safe {U : Type} (W : U → Bool) (a : Answer U) : Prop :=
  ∀ x, a = some x → valid W x = true

theorem full_valid {U : Type} (xs : List U) :
    valid (fun _ => true) xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [valid,ih]

theorem choose_stable {U : Type} (W : U → Bool) (Q : List (List U))
    (h : Safe W (choose (fun _ => true) Q)) :
    choose W Q = choose (fun _ => true) Q := by
  cases Q with
  | nil => rfl
  | cons x xs =>
    have he : choose (fun _ => true) (x::xs) = some x := by
      simp [choose,full_valid]
    have hv := h x he
    rw [he]
    simp [choose,hv]

def play {U : Type} (P : Policy U) (W : U → Bool) :
    Nat → List (Answer U) → List (Answer U)
  | 0, _ => []
  | n+1, hist =>
    let a := choose W (P hist)
    a :: play P W n (a::hist)

theorem adaptive_stable {U : Type} (P : Policy U) (W : U → Bool)
    (n : Nat) (hist : List (Answer U))
    (h : ∀ a ∈ play P (fun _ => true) n hist, Safe W a) :
    play P W n hist = play P (fun _ => true) n hist := by
  induction n generalizing hist with
  | zero => rfl
  | succ n ih =>
    let a := choose (fun _ => true) (P hist)
    have ha : Safe W a := h a (by simp [play,a])
    have he := choose_stable W (P hist) ha
    change choose W (P hist) :: play P W n (choose W (P hist)::hist) =
      a :: play P (fun _ => true) n (a::hist)
    rw [he]
    apply congrArg (List.cons a)
    apply ih
    intro b hb
    exact h b (by
      change b ∈ a :: play P (fun _ => true) n (a::hist)
      exact List.mem_cons_of_mem _ hb)

def size {U : Type} : Answer U → Nat
  | none => 0
  | some xs => xs.length

def exposure {U : Type} : List (Answer U) → Nat
  | [] => 0
  | a :: as => size a + exposure as

theorem choose_size {U : Type} (W : U → Bool) (Q : List (List U)) (t : Nat)
    (h : ∀ x ∈ Q, x.length ≤ t) : size (choose W Q) ≤ t := by
  induction Q with
  | nil => simp [choose,size]
  | cons x xs ih =>
    by_cases hv : valid W x = true
    · simpa [choose,hv,size] using h x (by simp)
    · simpa [choose,hv] using ih (fun y hy => h y (by simp [hy]))

theorem exposure_bound {U : Type} (P : Policy U) (W : U → Bool) (n t : Nat)
    (hist : List (Answer U))
    (h : ∀ hist x, x ∈ P hist → x.length ≤ t) :
    exposure (play P W n hist) ≤ n*t := by
  induction n generalizing hist with
  | zero => simp [play,exposure]
  | succ n ih =>
    have ha := choose_size W (P hist) t (h hist)
    have hb := ih (choose W (P hist)::hist)
    simp only [play,exposure,Nat.succ_mul]
    omega

def total : List Nat → Nat
  | [] => 0
  | a::as => a+total as

theorem sum_le {A : Type} (xs : List A) (f g : A → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    total (xs.map f) ≤ total (xs.map g) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,total]
    omega

theorem sum_scale {A : Type} (xs : List A) (f : A → Nat) (k : Nat) :
    total (xs.map (fun x => k*f x)) = k*total (xs.map f) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih,Nat.mul_add]

theorem sum_const {A : Type} (xs : List A) (k : Nat) :
    total (xs.map (fun _ => k)) = xs.length*k := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih,Nat.succ_mul,Nat.add_comm]

theorem sum_add {A : Type} (xs : List A) (f g : A → Nat) :
    total (xs.map (fun x => f x+g x)) =
      total (xs.map f)+total (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [total,ih]; omega

theorem sum_swap {A B : Type} (xs : List A) (ys : List B) (f : A → B → Nat) :
    total (xs.map (fun x => total (ys.map (f x)))) =
      total (ys.map (fun y => total (xs.map (fun x => f x y)))) := by
  induction xs with
  | nil => simp [total,sum_const]
  | cons x xs ih =>
    simp only [List.map_cons,total]
    rw [ih,← sum_add ys]

/-- Finite rational randomization can be represented by a list of coins
with repetitions. For each coin correct on the full input, at least R
deletion inputs fail. Every input has at least K successful coins.
This proves the scaled minimax upper bound (M+R)*K <= M*C. -/
theorem minimax_bound {C D : Type} (coins : List C) (ds : List D)
    (full : C → Bool) (fail : C → D → Nat) (R K : Nat)
    (hrow : ∀ c ∈ coins, R*(if full c then 1 else 0) ≤ total (ds.map (fail c)))
    (hfull : K ≤ total (coins.map (fun c => if full c then 1 else 0)))
    (hcol : ∀ d ∈ ds, total (coins.map (fun c => fail c d)) + K ≤ coins.length) :
    (ds.length+R)*K ≤ ds.length*coins.length := by
  have h1 := sum_le coins (fun c => R*(if full c then 1 else 0))
    (fun c => total (ds.map (fail c))) hrow
  rw [sum_scale] at h1
  have h2 := Nat.mul_le_mul_left R hfull
  have h3 := sum_le ds (fun d => total (coins.map (fun c => fail c d))+K)
    (fun _ => coins.length) hcol
  rw [sum_add,sum_const,sum_const] at h3
  rw [sum_swap coins ds fail] at h1
  rw [Nat.add_mul]
  omega

/-- Exact scaled optimum is attained by full-output mass M and
deleted-output mass R, with a miss fraction R/M.
Common success numerator M*M over denominator M*(M+R). -/
theorem attainment_identity (M R : Nat) (h : R ≤ M) :
    M*(M+R)-M*R = M*M ∧ (M+R)*(M*M) = M*(M*(M+R)) := by
  constructor
  · rw [Nat.mul_add]
    omega
  · ac_rfl

theorem single_deletion_two_thirds (N L C K : Nat)
    (hN : 0 < N) (hL : L ≤ N) (hC : 0 < C)
    (hK : 2*C ≤ 3*K)
    (hbound : (N+(N-L))*K ≤ N*C) : N ≤ 2*L := by
  by_cases hn : N ≤ 2*L
  · exact hn
  · have hpos : 0 < K := by omega
    have hcoeff : 3*N < 2*(N+(N-L)) := by omega
    have hh : N*(3*K) < N*(2*C) := calc
      N*(3*K) = (3*N)*K := by ac_rfl
      _ < (2*(N+(N-L)))*K := Nat.mul_lt_mul_of_pos_right hcoeff hpos
      _ = 2*((N+(N-L))*K) := by ac_rfl
      _ ≤ 2*(N*C) := Nat.mul_le_mul_left 2 hbound
      _ = N*(2*C) := by ac_rfl
    exact False.elim ((Nat.not_lt_of_ge (Nat.mul_le_mul_left N hK)) hh)

end RiemannR222

#print axioms RiemannR222.choose_stable
#print axioms RiemannR222.adaptive_stable
#print axioms RiemannR222.exposure_bound
#print axioms RiemannR222.sum_swap
#print axioms RiemannR222.minimax_bound
#print axioms RiemannR222.attainment_identity
#print axioms RiemannR222.single_deletion_two_thirds
