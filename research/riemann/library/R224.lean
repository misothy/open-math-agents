import R223

/-! R224: converse to the adaptive packing extraction. Fixed samples
are realized by padded singleton-relation queries, at most q of size t.
No packing oracle or probability axiom is used. -/
namespace RiemannR224
open RiemannR222 RiemannR223

def chunks {U : Type} (t : Nat) : Nat → List U → List (List U)
  | 0, _ => []
  | q+1, S => S.take t :: chunks t q (S.drop t)

theorem chunks_length {U : Type} (t q : Nat) (S : List U) :
    (chunks t q S).length = q := by
  induction q generalizing S with
  | zero => rfl
  | succ q ih => simp [chunks,ih]

theorem chunks_bound {U : Type} (t q : Nat) (S A : List U)
    (h : A ∈ chunks t q S) : A.length ≤ t := by
  induction q generalizing S with
  | zero => simp [chunks] at h
  | succ q ih =>
    rcases List.mem_cons.mp h with he | hm
    · subst A
      rw [List.length_take]
      exact Nat.min_le_left _ _
    · exact ih (S.drop t) hm

theorem chunks_flatten {U : Type} (t q : Nat) (S : List U)
    (h : S.length ≤ q*t) : (chunks t q S).flatten = S := by
  induction q generalizing S with
  | zero =>
    have he : S = [] := List.length_eq_zero_iff.mp (by omega)
    subst S
    rfl
  | succ q ih =>
    have hd : (S.drop t).length ≤ q*t := by
      rw [List.length_drop]
      rw [Nat.succ_mul] at h
      omega
    change S.take t ++ (chunks t q (S.drop t)).flatten = S
    rw [ih _ hd,List.take_append_drop]

def testGroups {U : Type} (W : U → Bool) (G : List (List U)) : List (Answer U) :=
  G.map (fun S => choose W [S])

def ok {U : Type} : List (Answer U) → Bool
  | [] => true
  | none :: _ => false
  | some _ :: xs => ok xs

theorem valid_append {U : Type} (W : U → Bool) (S T : List U) :
    valid W (S++T) = (valid W S && valid W T) := by
  induction S with
  | nil => rfl
  | cons x xs ih => simp [valid,ih,Bool.and_assoc]

theorem groups_ok {U : Type} (W : U → Bool) (G : List (List U)) :
    ok (testGroups W G) = valid W G.flatten := by
  induction G with
  | nil => rfl
  | cons S G ih =>
    change ok (choose W [S] :: testGroups W G) = valid W (S ++ G.flatten)
    rw [valid_append]
    by_cases h : valid W S = true
    · simp [choose,h,ok,ih]
    · have he : valid W S = false := by cases hv : valid W S <;> simp_all
      simp [choose,he,ok]

theorem valid_avoids {U : Type} [DecidableEq U] (S D : List U) :
    valid (fun v => decide (v ∉ D)) S = avoids S D := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    apply List.all_eq_true.mpr
    intro x hx
    have hh : ∀ v ∈ S, v ∉ D := by
      induction S with
      | nil => simp
      | cons a as ih =>
        simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
        intro v hv
        rcases List.mem_cons.mp hv with he | hv
        · subst v; exact h.1
        · exact ih h.2 v hv
    have hn : x ∉ S := fun hs => hh x hs hx
    simp [hn]
  · intro h
    apply valid_all
    intro v hv
    have hn : v ∉ D := by
      intro hd
      have hh := List.all_eq_true.mp h v hd
      simpa [hv] using hh
    simp [hn]

/-- Fixed query policy reads only the length of the accumulated history. -/
def schedule {U : Type} (G : List (List U)) : Policy U :=
  fun hist => [G[hist.length]?.getD []]

theorem scheduled_play {U : Type} (W : U → Bool) (G : List (List U))
    (hist : List (Answer U)) (q : Nat)
    (h : hist.length+q ≤ G.length) :
    play (schedule G) W q hist =
      testGroups W ((G.drop hist.length).take q) := by
  induction q generalizing hist with
  | zero => rfl
  | succ q ih =>
    have hn : hist.length < G.length := by omega
    have he : G[hist.length]? = some G[hist.length] := List.getElem?_eq_getElem hn
    have hd : G.drop hist.length = G[hist.length] :: G.drop (hist.length+1) := by
      exact List.drop_eq_getElem_cons hn
    simp only [play,schedule,he,Option.getD_some]
    rw [ih _ (by simp; omega),hd]
    rfl

theorem schedule_query_bound {U : Type} (S : List U) (q t : Nat)
    (hist : List (Answer U)) (A : List U)
    (h : A ∈ schedule (chunks t q S) hist) : A.length ≤ t := by
  simp only [schedule,List.mem_cons,List.mem_nil_iff,or_false] at h
  subst A
  cases he : (chunks t q S)[hist.length]? with
  | none => simp [he]
  | some a =>
    simp only [he,Option.getD_some]
    exact chunks_bound t q S a (List.mem_of_getElem? he)

theorem sample_policy_correct {U : Type} [DecidableEq U] (S D : List U)
    (q t : Nat) (h : S.length ≤ q*t) :
    ok (play (schedule (chunks t q S)) (fun v => decide (v ∉ D)) q []) =
      avoids S D := by
  rw [scheduled_play _ _ [] q (by simp [chunks_length])]
  simp only [List.length_nil,List.drop_zero]
  rw [List.take_of_length_le (by rw [chunks_length]; exact Nat.le_refl _),groups_ok,chunks_flatten t q S h]
  exact valid_avoids S D

theorem sample_full_correct {U : Type} (S : List U) (q t : Nat)
    (h : S.length ≤ q*t) :
    ok (play (schedule (chunks t q S)) (fun _ => true) q []) = true := by
  rw [scheduled_play _ _ [] q (by simp [chunks_length])]
  simp only [List.length_nil,List.drop_zero]
  rw [List.take_of_length_le (by rw [chunks_length]; exact Nat.le_refl _),groups_ok,chunks_flatten t q S h]
  exact full_valid S

def policy {U : Type} (q t : Nat) : Option (List U) → Policy U
  | none => fun _ => []
  | some S => schedule (chunks t q S)

def output {U : Type} : Option (List U) → List (Answer U) → Bool
  | none => fun _ => false
  | some _ => ok

theorem total_append (xs ys : List Nat) : total (xs++ys) = total xs+total ys := by
  induction xs with
  | nil => simp [total]
  | cons a as ih => simp [total,ih,Nat.add_assoc]

/-- Converse: realize the exact packing constraints in the actual R222
oracle model, with the same q,t and C equally likely outcomes. -/
theorem packing_to_policy {U : Type} [DecidableEq U]
    (F ds : List (List U)) (q t C K : Nat)
    (hK : K ≤ C) (hlen : F.length = K)
    (hs : ∀ S ∈ F, S.length ≤ q*t)
    (hm : ∀ D ∈ ds, missCount F D+K ≤ C) :
    ∃ coins : List (Option (List U)), coins.length = C ∧
      (∀ c ∈ coins, ∀ hist A, A ∈ policy q t c hist → A.length ≤ t) ∧
      K ≤ total (coins.map (fun c =>
        if output c (play (policy q t c) (fun _ => true) q []) then 1 else 0)) ∧
      ∀ D ∈ ds, total (coins.map (fun c =>
        if output c (play (policy q t c) (fun v => decide (v ∉ D)) q []) then 1 else 0)) + K ≤ C := by
  let coins := F.map some ++ List.replicate (C-K) none
  refine ⟨coins,by simp [coins,hlen]; omega,?_,?_,?_⟩
  · intro c hc hist A ha
    cases c with
    | none => simp [policy] at ha
    | some S => exact schedule_query_bound S q t hist A ha
  · have he : total ((F.map some).map (fun c =>
        if output c (play (policy q t c) (fun _ => true) q []) then 1 else 0)) = F.length := by
      rw [List.map_map]
      calc
        _ = total (F.map (fun _ => 1)) := by
          congr 1
          apply List.map_congr_left
          intro S hS
          change (if ok (play (schedule (chunks t q S)) (fun _ => true) q []) then 1 else 0) = 1
          rw [sample_full_correct S q t (hs S hS)]
          rfl
        _ = F.length := by rw [sum_const,Nat.mul_one]
    simp only [coins,List.map_append,total_append,he]
    omega
  · intro D hD
    have he : total ((F.map some).map (fun c =>
        if output c (play (policy q t c) (fun v => decide (v ∉ D)) q []) then 1 else 0)) = missCount F D := by
      rw [List.map_map]
      unfold missCount
      congr 1
      apply List.map_congr_left
      intro S hS
      change (if ok (play (schedule (chunks t q S)) (fun v => decide (v ∉ D)) q []) then 1 else 0) =
        (if avoids S D then 1 else 0)
      rw [sample_policy_correct S D q t (hs S hS)]
    have hz : total ((List.replicate (C-K) (none : Option (List U))).map (fun c =>
        if output c (play (policy q t c) (fun v => decide (v ∉ D)) q []) then 1 else 0)) = 0 := by
      calc
        _ = total ((List.replicate (C-K) (none : Option (List U))).map (fun _ => 0)) := by
          congr 1
          apply List.map_congr_left
          intro c hc
          have he : c = none := List.eq_of_mem_replicate hc
          subst c
          rfl
        _ = 0 := by rw [sum_const,Nat.mul_zero]
    simp only [coins,List.map_append,total_append,he,hz,Nat.add_zero]
    exact hm D hD

end RiemannR224

#print axioms RiemannR224.chunks_flatten
#print axioms RiemannR224.groups_ok
#print axioms RiemannR224.valid_avoids
#print axioms RiemannR224.scheduled_play
#print axioms RiemannR224.sample_policy_correct
#print axioms RiemannR224.packing_to_policy
