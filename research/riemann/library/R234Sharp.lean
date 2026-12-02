import R234

namespace RiemannR234Sharp
open RiemannR234

def canonical (q : Nat) : List Nat → Bool → Tree
  | [], _ => .abort
  | d::ds, true => .node false (List.replicate q (true,canonical q ds true))
  | d::ds, false => .node true
      (List.replicate (q-d) (false,canonical q ds false) ++
       List.replicate d (true,canonical q ds true))

theorem sum_append (xs ys : List Nat) :
    total (xs++ys) = total xs+total ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total,ih,Nat.add_assoc]

theorem sum_repeated {A : Type} (n : Nat) (a : A) (f : A → Nat) :
    total ((List.replicate n a).map f) = n*f a := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [List.replicate_succ,List.map_cons,total,ih,Nat.succ_mul,Nat.add_comm]

theorem bad_repeated (q d : Nat) (u v : Tree) :
    badCount (List.replicate (q-d) (false,u) ++ List.replicate d (true,v)) = q-d := by
  unfold badCount
  rw [List.map_append,sum_append,sum_repeated,sum_repeated]
  simp

theorem canonical_valid (q : Nat) (ds : List Nat) (b : Bool)
    (hd : ∀ d ∈ ds, d ≤ q) : Valid q ds b (canonical q ds b) := by
  induction ds generalizing b with
  | nil => trivial
  | cons d ds ih =>
    have hq := hd d (by simp)
    have ht : ∀ e ∈ ds, e ≤ q := fun e he => hd e (by simp [he])
    cases b with
    | true =>
      change (List.replicate q (true,canonical q ds true)).length = q ∧
        (∀ x ∈ List.replicate q (true,canonical q ds true), Valid q ds x.1 x.2) ∧
        true = true ∧ ∀ x ∈ List.replicate q (true,canonical q ds true), x.1 = true
      refine ⟨by simp,?_,rfl,?_⟩
      · intro x hx
        have he : x = (true,canonical q ds true) := List.eq_of_mem_replicate hx
        subst x
        exact ih true ht
      · intro x hx
        have he : x = (true,canonical q ds true) := List.eq_of_mem_replicate hx
        rw [he]
    | false =>
      let xs := List.replicate (q-d) (false,canonical q ds false) ++
        List.replicate d (true,canonical q ds true)
      change xs.length = q ∧ (∀ x ∈ xs, Valid q ds x.1 x.2) ∧ q-d ≤ badCount xs
      refine ⟨by simp [xs]; omega,?_,?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with he | he
        · have hh : x = (false,canonical q ds false) := List.eq_of_mem_replicate he
          subst x
          exact ih false ht
        · have hh : x = (true,canonical q ds true) := List.eq_of_mem_replicate he
          subst x
          exact ih true ht
      · rw [bad_repeated]
        exact Nat.le_refl _

theorem canonical_reject (q : Nat) (ds : List Nat) (b : Bool) :
    rejects q ds b (canonical q ds b) = if b then 0 else floorCount q ds := by
  induction ds generalizing b with
  | nil => cases b <;> rfl
  | cons d ds ih =>
    cases b with
    | true =>
      change total ((List.replicate q (true,canonical q ds true)).map
        (fun x => rejects q ds x.1 x.2)) = 0
      rw [sum_repeated]
      simp [ih true]
    | false =>
      change total ((List.replicate (q-d) (false,canonical q ds false) ++
        List.replicate d (true,canonical q ds true)).map
        (fun x => rejects q ds x.1 x.2)) = (q-d)*floorCount q ds
      rw [List.map_append,sum_append,sum_repeated,sum_repeated]
      simp [ih true,ih false]

/-- At the root force a deviation with exactly e repair challenges;
the remaining rounds use the optimal false/true continuation. -/
def firstWrong (q e : Nat) (ds : List Nat) : Tree :=
  .node true (List.replicate (q-e) (false,canonical q ds false) ++
    List.replicate e (true,canonical q ds true))

theorem first_wrong_valid (q e : Nat) (ds : List Nat)
    (he : e ≤ q) (hd : ∀ d ∈ ds, d ≤ q) :
    Valid q (e::ds) true (firstWrong q e ds) := by
  change Valid q (e::ds) false (canonical q (e::ds) false)
  apply canonical_valid
  intro d hm
  rcases List.mem_cons.mp hm with h | h
  · rw [h]; exact he
  · exact hd d h

theorem first_wrong_exact (q e : Nat) (ds : List Nat) :
    rejects q (e::ds) true (firstWrong q e ds) = floorCount q (e::ds) ∧
    deviations q (e::ds) (firstWrong q e ds) = mass q (e::ds) := by
  constructor
  · change rejects q (e::ds) false (canonical q (e::ds) false) = floorCount q (e::ds)
    exact canonical_reject q (e::ds) false
  · rfl

end RiemannR234Sharp

#print axioms RiemannR234Sharp.canonical_valid
#print axioms RiemannR234Sharp.canonical_reject
#print axioms RiemannR234Sharp.first_wrong_valid
#print axioms RiemannR234Sharp.first_wrong_exact
