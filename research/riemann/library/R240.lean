import R239
import R227Joint

namespace RiemannR240
open RiemannR225 (total Term contribution run)
open RiemannR227 (Layer step dp terminal total_scale total_zero rules runB inputBits inputWeight bitLists neutral)
open RiemannR227Joint (sum_swap sum_add term_sum)
open RiemannR239 (Tree root Valid leaves fold cache_exact groupTerms group_weighted)

abbrev Matrix (S : Type) := S → S → Nat

def action {S : Type} (ss : List S) (M : Matrix S) (f : S → Nat) (s : S) : Nat :=
  total (ss.map (fun t => M s t * f t))

def multiply {S : Type} (ss : List S) (M N : Matrix S) : Matrix S :=
  fun s t => total (ss.map (fun u => M s u * N u t))

def identity {S : Type} [DecidableEq S] : Matrix S :=
  fun s t => if s = t then 1 else 0

theorem pick {S : Type} [DecidableEq S] (ss : List S) (hn : ss.Nodup)
    (s : S) (hs : s ∈ ss) (f : S → Nat) :
    total (ss.map (fun t => if s = t then f t else 0)) = f s := by
  induction ss with
  | nil => simp at hs
  | cons a xs ih =>
    have h := List.nodup_cons.mp hn
    rcases List.mem_cons.mp hs with he | he
    · subst a
      have hz : total (xs.map (fun t => if s = t then f t else 0)) = 0 := by
        have hm : xs.map (fun t => if s = t then f t else 0) = xs.map (fun _ => 0) := by
          apply List.map_congr_left
          intro t ht
          have hne : s ≠ t := fun e => h.1 (e ▸ ht)
          simp [hne]
        rw [hm,total_zero]
      simp [total,hz]
    · have hne : s ≠ a := fun e => h.1 (e ▸ he)
      simp [total,hne,ih h.2 he]

theorem action_identity {S : Type} [DecidableEq S] (ss : List S)
    (hn : ss.Nodup) (he : ∀ s : S, s ∈ ss) (f : S → Nat) (s : S) :
    action ss identity f s = f s := by
  unfold action
  have hh : ss.map (fun t => identity s t * f t) =
      ss.map (fun t => if s = t then f t else 0) := by
    apply List.map_congr_left
    intro t _
    by_cases h : s = t <;> simp [identity,h]
  rw [hh,pick ss hn s (he s)]

theorem action_multiply {S : Type} (ss : List S) (M N : Matrix S)
    (f : S → Nat) (s : S) :
    action ss (multiply ss M N) f s = action ss M (action ss N f) s := by
  unfold action multiply
  have h : ∀ t : S, total (ss.map (fun u => M s u * N u t)) * f t =
      total (ss.map (fun u => M s u * (N u t * f t))) := by
    intro t
    rw [Nat.mul_comm,← total_scale]
    congr 1
    apply List.map_congr_left
    intro u _
    ac_rfl
  simp only [h]
  rw [sum_swap]
  congr 1
  apply List.map_congr_left
  intro u _
  rw [total_scale]

theorem action_injective {S : Type} [DecidableEq S] (ss : List S)
    (hn : ss.Nodup) (he : ∀ s : S, s ∈ ss) (M N : Matrix S)
    (h : ∀ f s, action ss M f s = action ss N f s) : M = N := by
  funext s t
  have hh := h (fun u => if t = u then 1 else 0) s
  have aux : ∀ A : Matrix S, action ss A (fun u => if t = u then 1 else 0) s = A s t := by
    intro A
    unfold action
    have hm : ss.map (fun u => A s u * (if t = u then 1 else 0)) =
        ss.map (fun u => if t = u then A s u else 0) := by
      apply List.map_congr_left
      intro u _
      by_cases hu : t = u <;> simp [hu]
    rw [hm,pick ss hn t (he t)]
  rw [aux M,aux N] at hh
  exact hh

theorem matrix_assoc {S : Type} [DecidableEq S] (ss : List S)
    (hn : ss.Nodup) (he : ∀ s : S, s ∈ ss) (M N P : Matrix S) :
    multiply ss (multiply ss M N) P = multiply ss M (multiply ss N P) := by
  apply action_injective ss hn he
  intro f s
  simp only [action_multiply]
  have hh : action ss (multiply ss N P) f = action ss N (action ss P f) :=
    funext (action_multiply ss N P f)
  rw [hh]

theorem matrix_left {S : Type} [DecidableEq S] (ss : List S)
    (hn : ss.Nodup) (he : ∀ s : S, s ∈ ss) (M : Matrix S) :
    multiply ss identity M = M := by
  apply action_injective ss hn he
  intro f s
  rw [action_multiply,action_identity ss hn he]

theorem matrix_right {S : Type} [DecidableEq S] (ss : List S)
    (hn : ss.Nodup) (he : ∀ s : S, s ∈ ss) (M : Matrix S) :
    multiply ss M identity = M := by
  apply action_injective ss hn he
  intro f s
  rw [action_multiply]
  have hh : action ss identity f = f := funext (action_identity ss hn he f)
  rw [hh]

def edge {I S : Type} [DecidableEq S] (l : Layer I S) (v : Bool)
    (s t : S × Bool) : Nat :=
  if step l v s = some t then l.weight v else 0

def transfer {I S : Type} [DecidableEq S] (l : Layer I S) : Matrix (S × Bool) :=
  fun s t => edge l false s t + edge l true s t

theorem edge_action {I S : Type} [DecidableEq S] (ss : List (S × Bool))
    (hn : ss.Nodup) (he : ∀ s : S × Bool, s ∈ ss)
    (l : Layer I S) (v : Bool) (f : S × Bool → Nat) (s : S × Bool) :
    action ss (edge l v) f s =
      match step l v s with
      | none => 0
      | some z => l.weight v * f z := by
  cases h : step l v s with
  | none => simp [action,edge,h,total_zero]
  | some z =>
    unfold action
    have hm : ss.map (fun t => edge l v s t * f t) =
        ss.map (fun t => if z = t then l.weight v * f t else 0) := by
      apply List.map_congr_left
      intro t _
      by_cases ht : z = t <;> simp [edge,h,ht]
    rw [hm,pick ss hn z (he z)]

theorem transfer_action {I S : Type} [DecidableEq S] (ss : List (S × Bool))
    (hn : ss.Nodup) (he : ∀ s : S × Bool, s ∈ ss)
    (l : Layer I S) (f : S × Bool → Nat) (s : S × Bool) :
    action ss (transfer l) f s =
      (match step l false s with | none => 0 | some z => l.weight false * f z) +
      (match step l true s with | none => 0 | some z => l.weight true * f z) := by
  have hh : action ss (transfer l) f s =
      action ss (edge l false) f s + action ss (edge l true) f s := by
    unfold action transfer
    simp only [Nat.add_mul,sum_add]
  rw [hh,edge_action ss hn he,edge_action ss hn he]

theorem matrix_dp {I S : Type} [DecidableEq S] (ss : List (S × Bool))
    (hn : ss.Nodup) (he : ∀ s : S × Bool, s ∈ ss)
    (a : Bool → Bool) (b : S → Bool) (ls : List (Layer I S)) (s : S × Bool) :
    action ss (fold identity (multiply ss) (ls.map transfer)) (terminal a b) s =
      dp a b ls s := by
  induction ls generalizing s with
  | nil => exact action_identity ss hn he _ _
  | cons l ls ih =>
    change action ss (multiply ss (transfer l) (fold identity (multiply ss) (ls.map transfer))) (terminal a b) s = _
    rw [action_multiply,transfer_action ss hn he]
    simp only [ih,dp]
    rfl

theorem cached_dp {I S : Type} [DecidableEq S] (ss : List (S × Bool))
    (hn : ss.Nodup) (he : ∀ s : S × Bool, s ∈ ss)
    (a : Bool → Bool) (b : S → Bool) (ls : List (Layer I S)) (s : S × Bool)
    (t : Tree (Matrix (S × Bool))) (hv : Valid (multiply ss) t)
    (hl : leaves t = ls.map transfer) :
    action ss (root t) (terminal a b) s = dp a b ls s := by
  rw [cache_exact identity (multiply ss) (matrix_left ss hn he)
    (matrix_right ss hn he) (matrix_assoc ss hn he) t hv,hl]
  exact matrix_dp ss hn he a b ls s

theorem fold_padding {S : Type} [DecidableEq S] (ss : List S)
    (hn : ss.Nodup) (he : ∀ s : S, s ∈ ss) (n : Nat) :
    fold (identity : Matrix S) (multiply ss) (List.replicate n identity) = identity := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,fold,ih]
    exact matrix_left ss hn he identity

theorem cached_padded_dp {I S : Type} [DecidableEq S] (ss : List (S × Bool))
    (hn : ss.Nodup) (he : ∀ s : S × Bool, s ∈ ss)
    (a : Bool → Bool) (b : S → Bool) (ls : List (Layer I S)) (s : S × Bool)
    (t : Tree (Matrix (S × Bool))) (hv : Valid (multiply ss) t) (n : Nat)
    (hl : leaves t = ls.map transfer ++ List.replicate n identity) :
    action ss (root t) (terminal a b) s = dp a b ls s := by
  rw [cache_exact identity (multiply ss) (matrix_left ss hn he)
    (matrix_right ss hn he) (matrix_assoc ss hn he) t hv,hl,
    RiemannR239.fold_append identity (multiply ss) (matrix_left ss hn he)
      (matrix_assoc ss hn he),fold_padding ss hn he,matrix_right ss hn he]
  exact matrix_dp ss hn he a b ls s

/-- All grouped cases can be read from actual finite cached matrices.
Explicit alignment, enumeration and ordered leaf invariants are retained. -/
theorem cached_grouped_count {I S : Type} [DecidableEq S]
    (ss : List (S × Bool)) (hn : ss.Nodup) (he : ∀ z : S × Bool, z ∈ ss)
    (A : List (RiemannR225.Layer I)) (start : Bool) (s : S)
    (a : Bool → Bool) (b : S → Bool) (xs : List (I → Bool))
    (align : Term I → List (Layer I S)) (pad : Term I → List I)
    (B : (I → Bool) → S) (W : (I → Bool) → Nat)
    (tree : Term I → Tree (Matrix (S × Bool))) (padding : Term I → Nat)
    (hv : ∀ T ∈ groupTerms A start, Valid (multiply ss) (tree T))
    (hl : ∀ T ∈ groupTerms A start, leaves (tree T) =
      (align T).map transfer ++ List.replicate (padding T) identity)
    (ha : ∀ T ∈ groupTerms A start, (rules (align T)).Perm (T.rules ++ (pad T).map neutral))
    (hb : ∀ T ∈ groupTerms A start, xs.map (fun x => inputBits x (align T)) =
      bitLists (align T).length)
    (hr : ∀ T ∈ groupTerms A start, ∀ x, runB x (align T) s = B x)
    (hw : ∀ T ∈ groupTerms A start, ∀ x, inputWeight x (align T) = W x) :
    total ((groupTerms A start).map (fun T => action ss (root (tree T)) (terminal a b) (s,T.base))) =
      total (xs.map (fun x => if a (run x A start) && b (B x) then W x else 0)) := by
  have hh : total ((groupTerms A start).map (fun T => action ss (root (tree T)) (terminal a b) (s,T.base))) =
      total ((groupTerms A start).map (fun T => total (xs.map (fun x =>
        contribution x a (if b (B x) then W x else 0) T)))) := by
    congr 1
    apply List.map_congr_left
    intro T hT
    rw [cached_padded_dp ss hn he a b (align T) (s,T.base) (tree T)
      (hv T hT) (padding T) (hl T hT),
      term_sum T (align T) (pad T) (ha T hT) xs (hb T hT) s a b]
    congr 1
    apply List.map_congr_left
    intro x _
    rw [hr T hT x,hw T hT x]
  rw [hh,sum_swap]
  congr 1
  apply List.map_congr_left
  intro x _
  rw [group_weighted]
  cases h1 : a (run x A start) <;> cases h2 : b (B x) <;> simp [h1,h2]

end RiemannR240

#print axioms RiemannR240.action_multiply
#print axioms RiemannR240.matrix_assoc
#print axioms RiemannR240.transfer_action
#print axioms RiemannR240.matrix_dp
#print axioms RiemannR240.cached_dp
#print axioms RiemannR240.cached_padded_dp
#print axioms RiemannR240.cached_grouped_count
