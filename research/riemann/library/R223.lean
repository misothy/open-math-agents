import R222

/-! R223: a finite packing normal form for adaptive deletion policies.
Samples are lists (repeated entries permitted). Padding to fixed-size
sets, and the classical packing-number interpretation, are written
corollaries rather than assumptions of the kernel theorem. -/
namespace RiemannR223
open RiemannR222

def avoids {U : Type} [DecidableEq U] (S D : List U) : Bool :=
  D.all (fun v => decide (v ∉ S))

def missCount {U : Type} [DecidableEq U] (F : List (List U)) (D : List U) : Nat :=
  total (F.map (fun S => if avoids S D then 1 else 0))

theorem avoids_stable {U : Type} [DecidableEq U] (P : Policy U)
    (q : Nat) (hist : List (Answer U)) (D : List U)
    (h : avoids (seen (play P (fun _ => true) q hist)) D = true) :
    play P (fun v => decide (v ∉ D)) q hist =
      play P (fun _ => true) q hist := by
  apply adaptive_stable
  intro a ha xs he
  subst a
  apply valid_all
  intro x hx
  have hn : x ∉ D := by
    intro hd
    have hh := List.all_eq_true.mp h x hd
    have hs : x ∈ seen (play P (fun _ => true) q hist) :=
      seen_contains _ xs ha x hx
    simpa [hs,avoids] using hh
  simp [hn]

def family {A S : Type} (coins : List A) (full : A → Bool) (sample : A → S) :
    List S := (coins.filter full).map sample

theorem family_sum {A S : Type} (coins : List A) (full : A → Bool)
    (sample : A → S) (f : S → Nat) :
    total ((family coins full sample).map f) =
      total (coins.map (fun c => if full c then f (sample c) else 0)) := by
  induction coins with
  | nil => rfl
  | cons c cs ih =>
    cases hc : full c <;> simp [family,List.filter_cons,hc,total] at ih ⊢ <;> omega

theorem family_length {A S : Type} (coins : List A) (full : A → Bool)
    (sample : A → S) :
    (family coins full sample).length =
      total (coins.map (fun c => if full c then 1 else 0)) := by
  induction coins with
  | nil => rfl
  | cons c cs ih =>
    cases hc : full c <;> simp [family,List.filter_cons,hc,total] at ih ⊢ <;> omega

theorem family_mem {A S : Type} (coins : List A) (full : A → Bool)
    (sample : A → S) (s : S) (h : s ∈ family coins full sample) :
    ∃ c ∈ coins, s = sample c := by
  unfold family at h
  obtain ⟨c,hc,he⟩ := List.mem_map.mp h
  exact ⟨c,(List.mem_filter.mp hc).1,he.symm⟩

theorem take_sum_le {A : Type} (xs : List A) (k : Nat) (f : A → Nat) :
    total ((xs.take k).map f) ≤ total (xs.map f) := by
  induction k generalizing xs with
  | zero => simp [total]
  | succ k ih =>
    cases xs with
    | nil => simp [total]
    | cons x xs =>
      have h := ih xs
      change f x + total ((xs.take k).map f) ≤ f x + total (xs.map f)
      omega

/-- All adaptive policies can be replaced, for the deletion promise,
by K fixed exposure samples and C-K unconditional deletion guesses.
Each deletion set is missed by at most C-K of the samples. -/
theorem policy_to_packing {U A : Type} [DecidableEq U]
    (coins : List A) (P : A → Policy U) (out : A → List (Answer U) → Bool)
    (ds : List (List U)) (q t K : Nat)
    (hquery : ∀ c hist x, x ∈ P c hist → x.length ≤ t)
    (hfull : K ≤ total (coins.map (fun c =>
      if out c (play (P c) (fun _ => true) q []) then 1 else 0)))
    (hdel : ∀ D ∈ ds, total (coins.map (fun c =>
      if out c (play (P c) (fun v => decide (v ∉ D)) q []) then 1 else 0)) + K ≤ coins.length) :
    ∃ F : List (List U), F.length = K ∧
      (∀ S ∈ F, S.length ≤ q*t) ∧
      (∀ D ∈ ds, missCount F D + K ≤ coins.length) := by
  let full := fun c => out c (play (P c) (fun _ => true) q [])
  let sample := fun c => seen (play (P c) (fun _ => true) q [])
  let G := family coins full sample
  have hlen : K ≤ G.length := by
    rw [show G = family coins full sample from rfl, family_length]
    exact hfull
  refine ⟨G.take K,?_,?_,?_⟩
  · rw [List.length_take, Nat.min_eq_left hlen]
  · intro S hS
    obtain ⟨c,_,he⟩ := family_mem coins full sample S (List.mem_of_mem_take hS)
    rw [he]
    change (seen (play (P c) (fun _ => true) q [])).length ≤ q*t
    rw [seen_length]
    exact exposure_bound (P c) _ q t [] (hquery c)
  · intro D hd
    have h1 := sum_le coins (fun c => if full c then
      (if avoids (sample c) D then 1 else 0) else 0)
      (fun c => if out c (play (P c) (fun v => decide (v ∉ D)) q []) then 1 else 0)
      (by
        intro c _
        by_cases hf : full c = true
        · by_cases hm : avoids (sample c) D = true
          · have hs := avoids_stable (P c) q [] D hm
            change out c (play (P c) (fun _ => true) q []) = true at hf
            change (if full c then (if avoids (sample c) D then 1 else 0) else 0) ≤
              (if out c (play (P c) (fun v => decide (v ∉ D)) q []) then 1 else 0)
            rw [hs,hf,hm]
            have hf' : full c = true := hf
            simp [hf']
          · simp [hf,hm]
        · simp [hf])
    rw [← family_sum coins full sample (fun S => if avoids S D then 1 else 0)] at h1
    have h2 := take_sum_le G K (fun S => if avoids S D then 1 else 0)
    have h3 := hdel D hd
    change missCount (G.take K) D + K ≤ coins.length
    unfold missCount
    change total ((G.take K).map (fun S => if avoids S D then 1 else 0)) ≤
      total (G.map (fun S => if avoids S D then 1 else 0)) at h2
    change total (G.map (fun S => if avoids S D then 1 else 0)) ≤ _ at h1
    omega

/-- For a fixed sample family, correct full outcomes are exactly its
length; correct deletion outcomes are C minus the miss count. -/
theorem packing_guarantee (C K misses : Nat) (hK : K ≤ C)
    (hm : misses ≤ K) :
    K ≤ C-misses ↔ misses+K ≤ C := by omega

end RiemannR223

#print axioms RiemannR223.avoids_stable
#print axioms RiemannR223.family_sum
#print axioms RiemannR223.family_length
#print axioms RiemannR223.take_sum_le
#print axioms RiemannR223.policy_to_packing
#print axioms RiemannR223.packing_guarantee
