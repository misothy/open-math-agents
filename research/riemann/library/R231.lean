import R230Probability

/-! R231: finite probabilistic covering, via exact list counts.
The witness list is nonuniform; the proof makes no search-time claim. -/
namespace RiemannR231
open RiemannR230 (total)
open RiemannR230Probability (count count_flat count_map sum_le sum_scale sum_const)

def trials {T : Type} (pool : List T) : Nat → List (List T)
  | 0 => [[]]
  | n+1 => pool.flatMap (fun t => (trials pool n).map (List.cons t))

def miss {X T : Type} (hit : X → T → Bool) (x : X) : List T → Bool
  | [] => true
  | t::ts => !hit x t && miss hit x ts

theorem trials_length {T : Type} (pool : List T) (n : Nat) :
    (trials pool n).length = pool.length^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (pool.flatMap (fun t => (trials pool n).map (List.cons t))).length = _
    rw [RiemannR230.flat_const_length _ _ (pool.length^n) (by intro t _; simp [ih]),Nat.pow_succ]
    exact Nat.mul_comm _ _

theorem trials_spec {T : Type} (pool : List T) (n : Nat) (ts : List T)
    (h : ts ∈ trials pool n) : ts.length = n ∧ ∀ t ∈ ts, t ∈ pool := by
  induction n generalizing ts with
  | zero => simp [trials] at h; subst ts; simp
  | succ n ih =>
    obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨us,hu,he⟩ := List.mem_map.mp hm
    subst ts
    obtain ⟨hl,ha⟩ := ih us hu
    exact ⟨by simp [hl],by intro v hv; rcases List.mem_cons.mp hv with h | h
                           · exact h ▸ ht
                           · exact ha v h⟩

theorem count_false {A : Type} (xs : List A) :
    count (fun _ => false) xs = 0 := by
  simp [count,sum_const]

theorem miss_count {X T : Type} (hit : X → T → Bool) (x : X)
    (pool : List T) (n : Nat) :
    count (miss hit x) (trials pool n) =
      (count (fun t => !hit x t) pool)^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change count (miss hit x) (pool.flatMap (fun t => (trials pool n).map (List.cons t))) = _
    rw [count_flat]
    have he : (pool.map (fun t => count (miss hit x) ((trials pool n).map (List.cons t)))) =
      pool.map (fun t => (count (fun t => !hit x t) pool)^n * (if !hit x t then 1 else 0)) := by
      apply List.map_congr_left
      intro t _
      rw [count_map]
      cases h : hit x t
      · simpa [miss,h] using ih
      · simp [miss,h,count_false]
    rw [he,sum_scale,Nat.pow_succ]
    rfl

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

theorem count_pos {A : Type} (p : A → Bool) (xs : List A) (x : A)
    (hx : x ∈ xs) (hp : p x = true) : 1 ≤ count p xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with he | hm
    · subst y
      simp [count,total,hp]
    · have h := ih hm
      unfold count at h
      simp only [count,List.map_cons,total]
      omega

theorem not_miss {X T : Type} (hit : X → T → Bool) (x : X) (ts : List T) :
    miss hit x ts = false ↔ ∃ t ∈ ts, hit x t = true := by
  induction ts with
  | nil => simp [miss]
  | cons t ts ih =>
    cases h : hit x t
    · constructor
      · intro hm
        have ht : miss hit x ts = false := by simpa [miss,h] using hm
        obtain ⟨v,hv,hh⟩ := ih.mp ht
        exact ⟨v,List.mem_cons_of_mem _ hv,hh⟩
      · rintro ⟨v,hv,hh⟩
        rcases List.mem_cons.mp hv with he | he
        · subst v
          simp [h] at hh
        · have hm := ih.mpr ⟨v,he,hh⟩
          simp [miss,h,hm]
    · constructor
      · intro _
        exact ⟨t,by simp,h⟩
      · intro _
        simp [miss,h]

/-- Exact finite union bound yields a list of n trials hitting every
listed target. No probability measure or independence axiom is assumed. -/
theorem covering_list {X T : Type} (hit : X → T → Bool)
    (targets : List X) (pool : List T) (n M : Nat)
    (hm : ∀ x ∈ targets, count (fun t => !hit x t) pool ≤ M)
    (hsize : targets.length*M^n < pool.length^n) :
    ∃ ts : List T, ts.length = n ∧ (∀ t ∈ ts, t ∈ pool) ∧
      ∀ x ∈ targets, ∃ t ∈ ts, hit x t = true := by
  classical
  by_cases he : ∃ ts ∈ trials pool n, ∀ x ∈ targets, miss hit x ts = false
  · obtain ⟨ts,ht,hh⟩ := he
    obtain ⟨hl,ha⟩ := trials_spec pool n ts ht
    exact ⟨ts,hl,ha,fun x hx => (not_miss hit x ts).mp (hh x hx)⟩
  · have h1 := sum_le (trials pool n) (fun _ => 1)
      (fun ts => count (fun x => miss hit x ts) targets)
      (by
        intro ts ht
        have hbad : ∃ x ∈ targets, miss hit x ts = true := by
          by_cases hn : ∃ x ∈ targets, miss hit x ts = true
          · exact hn
          · exfalso
            apply he
            refine ⟨ts,ht,?_⟩
            intro x hx
            cases h : miss hit x ts
            · rfl
            · exact False.elim (hn ⟨x,hx,h⟩)
        obtain ⟨x,hx,hp⟩ := hbad
        exact count_pos _ _ x hx hp)
    rw [sum_const,Nat.mul_one,trials_length] at h1
    unfold count at h1
    rw [sum_swap] at h1
    have h2 := sum_le targets
      (fun x => count (miss hit x) (trials pool n)) (fun _ => M^n)
      (by
        intro x hx
        change count (miss hit x) (trials pool n) ≤ M^n
        rw [miss_count]
        exact Nat.pow_le_pow_left (hm x hx) n)
    rw [sum_const] at h2
    change pool.length^n ≤ total (targets.map (fun x => count (miss hit x) (trials pool n))) at h1
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans h1 h2) hsize)

end RiemannR231

#print axioms RiemannR231.trials_length
#print axioms RiemannR231.trials_spec
#print axioms RiemannR231.miss_count
#print axioms RiemannR231.not_miss
#print axioms RiemannR231.covering_list
