import Std

/-! R221: exact natural-weight dynamic programming and path multiplicity.
The finite state enumeration is explicit. No claim of a kernel-verified
semiring circuit-size bound is made. -/
namespace RiemannR221

abbrev Edge (S : Type) := S → S → Nat

def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

theorem total_append (xs ys : List Nat) :
    total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih,Nat.add_assoc]

theorem total_scale (a : Nat) (xs : List Nat) :
    total (xs.map (fun x => a*x)) = a * total xs := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih,Nat.mul_add]

theorem total_flatMap {S : Type} (xs : List S) (f : S → List Nat) :
    total (xs.flatMap f) = total (xs.map (fun x => total (f x))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [List.flatMap_cons,total_append,total,ih]

/-- Bellman recurrence for a layered weighted graph, allowing arbitrary
noninvertible transitions. All sums use the supplied state list. -/
def dp {S : Type} (states : List S) (terminal : S → Nat) :
    List (Edge S) → S → Nat
  | [], a => terminal a
  | e :: es, a => total (states.map (fun b => e a b * dp states terminal es b))

/-- Explicit enumeration of all state-sequence weights, including zero
weights for forbidden edges. Unlike dp, this grows exponentially. -/
def pathWeights {S : Type} (states : List S) (terminal : S → Nat) :
    List (Edge S) → S → List Nat
  | [], a => [terminal a]
  | e :: es, a =>
    states.flatMap (fun b => (pathWeights states terminal es b).map (fun w => e a b*w))

theorem dp_eq_path_sum {S : Type} (states : List S) (terminal : S → Nat)
    (es : List (Edge S)) (a : S) :
    dp states terminal es a = total (pathWeights states terminal es a) := by
  induction es generalizing a with
  | nil => simp [dp,pathWeights,total]
  | cons e es ih =>
    simp only [dp,pathWeights,total_flatMap,total_scale]
    congr 1
    apply List.map_congr_left
    intro b _
    rw [ih b]

abbrev Rel (S : Type) := S → S → Prop

/-- An explicit history is the list of oriented edges, not merely an
existential reachability assertion. -/
def History {S : Type} : List (Rel S) → S → S → List (S × S) → Prop
  | [], a, b, h => a = b ∧ h = []
  | r :: rs, a, b, h =>
    ∃ c t, r a c ∧ History rs c b t ∧ h = (a,c) :: t

theorem history_append {S : Type} (rs ts : List (Rel S)) (a b : S)
    (h : List (S × S)) :
    History (rs ++ ts) a b h ↔
      ∃ c u v, History rs a c u ∧ History ts c b v ∧ h = u ++ v := by
  induction rs generalizing a h with
  | nil =>
    constructor
    · intro he
      exact ⟨a,[],h,⟨rfl,rfl⟩,he,rfl⟩
    · rintro ⟨c,u,v,⟨rfl,rfl⟩,hv,rfl⟩
      exact hv
  | cons r rs ih =>
    constructor
    · rintro ⟨c,t,hr,ht,rfl⟩
      obtain ⟨z,u,v,hu,hv,he⟩ := (ih c t).mp ht
      exact ⟨z,(a,c)::u,v,⟨c,u,hr,hu,rfl⟩,hv,by simp [he]⟩
    · rintro ⟨z,u,v,hu,hv,rfl⟩
      obtain ⟨c,t,hr,ht,rfl⟩ := hu
      exact ⟨c,t++v,hr,(ih c (t++v)).mpr ⟨z,t,v,ht,hv,rfl⟩,rfl⟩

def graph {S : Type} (f : S → S) : Rel S := fun a b => f a = b
def run {S : Type} : List (S → S) → S → S
  | [], a => a
  | f :: fs, a => run fs (f a)
def forwardHistory {S : Type} : List (S → S) → S → List (S × S)
  | [], _ => []
  | f :: fs, a => (a,f a) :: forwardHistory fs (f a)

theorem deterministic_history {S : Type} (fs : List (S → S)) (a b : S)
    (h : List (S × S)) :
    History (fs.map graph) a b h ↔ run fs a = b ∧ h = forwardHistory fs a := by
  induction fs generalizing a h with
  | nil => rfl
  | cons f fs ih =>
    constructor
    · rintro ⟨c,t,hc,ht,rfl⟩
      change f a = c at hc
      subst c
      obtain ⟨he,hh⟩ := (ih (f a) t).mp ht
      exact ⟨he,by simp [forwardHistory,hh]⟩
    · rintro ⟨he,hh⟩
      exact ⟨f a,forwardHistory fs (f a),rfl,(ih _ _).mpr ⟨he,rfl⟩,hh⟩

def flipRel {S : Type} (r : Rel S) : Rel S := fun a b => r b a
def reverseHistory {S : Type} (h : List (S × S)) : List (S × S) :=
  h.reverse.map Prod.swap

theorem reverseHistory_cons {S : Type} (a b : S) (h : List (S × S)) :
    reverseHistory ((a,b)::h) = reverseHistory h ++ [(b,a)] := by
  simp [reverseHistory,List.reverse_cons,List.map_append]

theorem reverseHistory_involution {S : Type} (h : List (S × S)) :
    reverseHistory (reverseHistory h) = h := by
  simp [reverseHistory,List.map_map,Function.comp_def,Prod.swap_swap]

theorem history_reverse_forward {S : Type} (rs : List (Rel S)) (a b : S)
    (h : List (S × S)) (hh : History rs a b h) :
    History (rs.reverse.map flipRel) b a (reverseHistory h) := by
  induction rs generalizing a h with
  | nil =>
    obtain ⟨rfl,rfl⟩ := hh
    exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    obtain ⟨c,t,hr,ht,rfl⟩ := hh
    rw [List.reverse_cons,List.map_append,history_append,reverseHistory_cons]
    refine ⟨c,reverseHistory t,[(c,a)],ih c t ht,?_,rfl⟩
    exact ⟨a,[],hr,⟨rfl,rfl⟩,rfl⟩

theorem reverse_rel_involution {S : Type} (rs : List (Rel S)) :
    ((rs.reverse.map flipRel).reverse.map flipRel) = rs := by
  simp [List.map_map,Function.comp_def] <;>
    change rs.map (fun r => r) = rs <;> simp

theorem history_reverse_iff {S : Type} (rs : List (Rel S)) (a b : S)
    (h : List (S × S)) :
    History (rs.reverse.map flipRel) b a h ↔ History rs a b (reverseHistory h) := by
  constructor
  · intro hh
    have hr := history_reverse_forward _ _ _ _ hh
    rw [reverse_rel_involution] at hr
    exact hr
  · intro hh
    have hr := history_reverse_forward _ _ _ _ hh
    rw [reverseHistory_involution] at hr
    exact hr

/-- The reversed deterministic segment has precisely one compatible
edge history when its forward start and end are fixed and compatible. -/
theorem reversed_history_unique {S : Type} (fs : List (S → S)) (a b : S)
    (h : List (S × S)) :
    History ((fs.map graph).reverse.map flipRel) b a h ↔
      run fs a = b ∧ h = reverseHistory (forwardHistory fs a) := by
  rw [history_reverse_iff,deterministic_history]
  constructor
  · rintro ⟨he,hh⟩
    have hr := congrArg reverseHistory hh
    rw [reverseHistory_involution] at hr
    exact ⟨he,hr⟩
  · rintro ⟨he,rfl⟩
    exact ⟨he,reverseHistory_involution _⟩

end RiemannR221

#print axioms RiemannR221.dp_eq_path_sum
#print axioms RiemannR221.history_append
#print axioms RiemannR221.deterministic_history
#print axioms RiemannR221.reverseHistory_involution
#print axioms RiemannR221.history_reverse_iff
#print axioms RiemannR221.reversed_history_unique
