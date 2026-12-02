import R216

/-! R219: finite rooted-tree decompositions and the actual R50 primal
graph. Bag bounds use list length (duplicates can only increase it).
A rooted tree has a unique parent off the root and a strictly
decreasing natural level along each such parent edge. -/
namespace RiemannR219
open RiemannR216 (R50Var R50Extra Formula Clause Lit zeroAux binary ternary positive negative)

inductive Walk {T : Type} (par : T → T) (ok : T → Prop) : T → T → Prop where
  | refl (t : T) : ok t → Walk par ok t t
  | step {t u : T} : (par t = u ∨ par u = t) → ok t → ok u → Walk par ok t u
  | trans {t u v : T} : Walk par ok t u → Walk par ok u v → Walk par ok t v

theorem walk_reverse {T : Type} {par : T → T} {ok : T → Prop}
    {t u : T} (h : Walk par ok t u) : Walk par ok u t := by
  induction h with
  | refl t ht => exact Walk.refl t ht
  | step he ht hu => exact Walk.step he.symm hu ht
  | trans _ _ h1 h2 => exact Walk.trans h2 h1

theorem walk_map {T U : Type} {p : T → T} {q : U → U}
    {a : T → Prop} {b : U → Prop} (f : T → U)
    (hp : ∀ t, q (f t) = f (p t)) (hb : ∀ t, a t → b (f t))
    {t u : T} (h : Walk p a t u) : Walk q b (f t) (f u) := by
  induction h with
  | refl t ht => exact Walk.refl _ (hb t ht)
  | @step t u he ht hu =>
    apply Walk.step _ (hb t ht) (hb u hu)
    rcases he with he | he
    · exact Or.inl ((hp t).trans (congrArg f he))
    · exact Or.inr ((hp u).trans (congrArg f he))
  | trans _ _ h1 h2 => exact Walk.trans h1 h2

structure TreeData (T : Type) where
  root : T
  parent : T → T
  level : T → Nat
  root_parent : parent root = root
  lower : ∀ t, t ≠ root → level (parent t) < level t
  nodes : List T
  complete : ∀ t, t ∈ nodes

theorem root_walk_bound {T : Type} (D : TreeData T) (ok : T → Prop)
    (hall : ∀ t, ok t) (n : Nat) :
    ∀ t, D.level t ≤ n → Walk D.parent ok t D.root := by
  induction n with
  | zero =>
    intro t ht
    by_cases h : t = D.root
    · subst t; exact Walk.refl _ (hall _)
    · have hlt := D.lower t h
      omega
  | succ n ih =>
    intro t ht
    by_cases h : t = D.root
    · subst t; exact Walk.refl _ (hall _)
    · have hlt := D.lower t h
      exact Walk.trans (Walk.step (Or.inl rfl) (hall t) (hall (D.parent t)))
        (ih (D.parent t) (by omega))

theorem root_walk {T : Type} (D : TreeData T) (ok : T → Prop)
    (hall : ∀ t, ok t) (t : T) : Walk D.parent ok t D.root :=
  root_walk_bound D ok hall (D.level t) t (Nat.le_refl _)

structure Decomp (T V : Type) (E : V → V → Prop) (s : Nat) where
  tree : TreeData T
  bag : T → List V
  bound : ∀ t, (bag t).length ≤ s
  cover : ∀ v, ∃ t, v ∈ bag t
  edge : ∀ v u, E v u → ∃ t, v ∈ bag t ∧ u ∈ bag t
  connected : ∀ v t u, v ∈ bag t → v ∈ bag u →
    Walk tree.parent (fun t => v ∈ bag t) t u

inductive Node (T I : Type) where
  | base : T → Node T I
  | gate : I → Node T I
  | flags : Node T I

def liftParent {T I : Type} (D : TreeData T) (home : I → T) :
    Node T I → Node T I
  | .base t => .base (D.parent t)
  | .gate i => .base (home i)
  | .flags => .base D.root

def liftLevel {T I : Type} (D : TreeData T) (home : I → T) :
    Node T I → Nat
  | .base t => D.level t
  | .gate i => D.level (home i)+1
  | .flags => D.level D.root+1

def liftTree {T I : Type} (D : TreeData T) (home : I → T)
    (is : List I) (hi : ∀ i, i ∈ is) : TreeData (Node T I) where
  root := .base D.root
  parent := liftParent D home
  level := liftLevel D home
  root_parent := congrArg Node.base D.root_parent
  lower := by
    intro t ht
    cases t with
    | base t =>
      exact D.lower t (fun h => ht (congrArg Node.base h))
    | gate i => simp [liftParent,liftLevel]
    | flags => simp [liftParent,liftLevel]
  nodes := D.nodes.map Node.base ++ is.map Node.gate ++ [Node.flags]
  complete := by
    intro t
    cases t with
    | base t => simp [D.complete t]
    | gate i => simp [hi i]
    | flags => simp

def liftBag {T I : Type} (bag : T → List I) : Node T I → List (R50Var I)
  | .base t => .b :: (bag t).map R50Var.original
  | .gate i => [.b,.original i,.z i]
  | .flags => [.a,.b]

theorem original_mem_base {T I : Type} (bag : T → List I) (i : I) (t : T) :
    R50Var.original i ∈ liftBag bag (.base t) ↔ i ∈ bag t := by
  simp [liftBag]

theorem b_mem {T I : Type} (bag : T → List I) (t : Node T I) :
    R50Var.b ∈ liftBag bag t := by
  cases t <;> simp [liftBag]

theorem a_unique {T I : Type} (bag : T → List I) (t : Node T I)
    (h : R50Var.a ∈ liftBag bag t) : t = .flags := by
  cases t <;> simp_all [liftBag]

theorem z_unique {T I : Type} (bag : T → List I) (i : I) (t : Node T I)
    (h : R50Var.z i ∈ liftBag bag t) : t = .gate i := by
  cases t with
  | base t => simp [liftBag] at h
  | gate j =>
    have he : i = j := by simpa [liftBag] using h
    subst j; rfl
  | flags => simp [liftBag] at h

theorem lifted_connected {T I : Type} {E : I → I → Prop} {s : Nat}
    (D : Decomp T I E s) (home : I → T) (hh : ∀ i, i ∈ D.bag (home i))
    (is : List I) (hi : ∀ i, i ∈ is)
    (v : R50Var I) (t u : Node T I)
    (ht : v ∈ liftBag D.bag t) (hu : v ∈ liftBag D.bag u) :
    Walk (liftParent D.tree home) (fun t => v ∈ liftBag D.bag t) t u := by
  cases v with
  | a =>
    have he := a_unique D.bag t ht
    have hf := a_unique D.bag u hu
    subst t; subst u
    exact Walk.refl _ ht
  | z i =>
    have he := z_unique D.bag i t ht
    have hf := z_unique D.bag i u hu
    subst t; subst u
    exact Walk.refl _ ht
  | b =>
    have h1 := root_walk (liftTree D.tree home is hi) _ (b_mem D.bag) t
    have h2 := root_walk (liftTree D.tree home is hi) _ (b_mem D.bag) u
    exact Walk.trans h1 (walk_reverse h2)
  | original i =>
    have toHome : ∀ j : Node T I, R50Var.original i ∈ liftBag D.bag j →
        Walk (liftParent D.tree home) (fun t => R50Var.original i ∈ liftBag D.bag t)
          j (.base (home i)) := by
      intro j hj
      cases j with
      | base j =>
        exact walk_map Node.base (fun _ => rfl)
          (fun t h => (original_mem_base D.bag i t).mpr h)
          (D.connected i j (home i) ((original_mem_base D.bag i j).mp hj) (hh i))
      | gate j =>
        have he : i = j := by simpa [liftBag] using hj
        subst j
        exact Walk.step (Or.inl rfl) hj ((original_mem_base D.bag i (home i)).mpr (hh i))
      | flags => simp [liftBag] at hj
    exact Walk.trans (toHome t ht) (walk_reverse (toHome u hu))

def Primal {V : Type} (G : Formula V) (v u : V) : Prop :=
  v ≠ u ∧ ∃ c a b, G c ∧ c (v,a) ∧ c (u,b)

def OriginalEdge {I : Type} (G : Formula (R50Var I)) (i j : I) : Prop :=
  Primal G (.original i) (.original j)

def Expanded {I : Type} (G : Formula (R50Var I)) : Formula (R50Var I) :=
  fun c => G c ∨ R50Extra I c

theorem free_original {I : Type} (v : R50Var I) (h : zeroAux v = none) :
    ∃ i, v = .original i := by
  cases v with
  | original i => exact ⟨i,rfl⟩
  | a => contradiction
  | b => contradiction
  | z i => contradiction

theorem extra_clause_cover {T I : Type} (bag : T → List I)
    (c : Clause (R50Var I)) (hc : R50Extra I c) :
    ∃ t : Node T I, ∀ l, c l → l.1 ∈ liftBag bag t := by
  cases hc with
  | flags =>
    refine ⟨.flags,?_⟩
    intro l hl
    rcases hl with h | h <;> subst l <;> simp [liftBag,negative]
  | gateLeft i =>
    refine ⟨.gate i,?_⟩
    intro l hl
    rcases hl with h | h <;> subst l <;> simp [liftBag,negative,positive]
  | gateRight i =>
    refine ⟨.gate i,?_⟩
    intro l hl
    rcases hl with h | h <;> subst l <;> simp [liftBag,negative,positive]
  | gateForward i =>
    refine ⟨.gate i,?_⟩
    intro l hl
    rcases hl with h | h | h <;> subst l <;> simp [liftBag,negative,positive]

/-- Concrete finite rooted-tree decomposition of the actual R50 CNF.
If the old bag-size bound is s, the new bound is max(s+1,3). -/
theorem misothy_r50_tree_decomposition {T I : Type}
    (G : Formula (R50Var I)) (s : Nat)
    (hfree : ∀ c, G c → ∀ l, c l → zeroAux l.1 = none)
    (D : Decomp T I (OriginalEdge G) s)
    (is : List I) (hi : ∀ i, i ∈ is) :
    Nonempty (Decomp (Node T I) (R50Var I) (Primal (Expanded G)) (max (s+1) 3)) := by
  classical
  let home : I → T := fun i => Classical.choose (D.cover i)
  have hh : ∀ i, i ∈ D.bag (home i) := fun i => Classical.choose_spec (D.cover i)
  refine ⟨{ tree := liftTree D.tree home is hi
            bag := liftBag D.bag
            bound := ?_
            cover := ?_
            edge := ?_
            connected := ?_ }⟩
  · intro t
    cases t with
    | base t =>
      simpa [liftBag] using Nat.le_trans (Nat.succ_le_succ (D.bound t)) (Nat.le_max_left (s+1) 3)
    | gate i => simpa [liftBag] using Nat.le_max_right (s+1) 3
    | flags =>
      simp only [liftBag,List.length_cons,List.length_nil]
      exact Nat.le_trans (by decide : 2 ≤ 3) (Nat.le_max_right _ _)
  · intro v
    cases v with
    | original i => exact ⟨.base (home i),(original_mem_base D.bag i _).mpr (hh i)⟩
    | a => exact ⟨.flags,by simp [liftBag]⟩
    | b => exact ⟨.flags,by simp [liftBag]⟩
    | z i => exact ⟨.gate i,by simp [liftBag]⟩
  · intro v u he
    obtain ⟨hne,c,a,b,hc,hv,hu⟩ := he
    rcases hc with hc | hc
    · obtain ⟨i,rfl⟩ := free_original v (hfree c hc (v,a) hv)
      obtain ⟨j,rfl⟩ := free_original u (hfree c hc (u,b) hu)
      obtain ⟨t,ht,hu⟩ := D.edge i j ⟨hne,c,a,b,hc,hv,hu⟩
      exact ⟨.base t,(original_mem_base D.bag i t).mpr ht,
        (original_mem_base D.bag j t).mpr hu⟩
    · obtain ⟨t,ht⟩ := extra_clause_cover D.bag c hc
      exact ⟨t,ht (v,a) hv,ht (u,b) hu⟩
  · exact lifted_connected D home hh is hi

def variables {I : Type} (is : List I) : List (R50Var I) :=
  [.a,.b] ++ is.map R50Var.original ++ is.map R50Var.z

def gateClauses {I : Type} (i : I) : List (Clause (R50Var I)) :=
  [binary (negative (.z i)) (positive .b),
   binary (negative (.z i)) (positive (.original i)),
   ternary (positive (.z i)) (negative .b) (negative (.original i))]

def emitGates {I : Type} : List I → List (Clause (R50Var I))
  | [] => []
  | i :: is => gateClauses i ++ emitGates is

def emitted {I : Type} (is : List I) : List (Clause (R50Var I)) :=
  binary (negative .a) (negative .b) :: emitGates is

theorem variable_list_length {I : Type} (is : List I) :
    (variables is).length = 2*is.length+2 := by
  simp [variables]; omega

theorem gate_list_length {I : Type} (is : List I) :
    (emitGates is).length = 3*is.length := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [emitGates,gateClauses,ih]; omega

theorem clause_list_length {I : Type} (is : List I) :
    (emitted is).length = 3*is.length+1 := by
  simp [emitted,gate_list_length]

theorem emitGates_mem {I : Type} (is : List I) (c : Clause (R50Var I)) :
    c ∈ emitGates is ↔ ∃ i ∈ is, c ∈ gateClauses i := by
  induction is with
  | nil => simp [emitGates]
  | cons i is ih =>
    simp only [emitGates,List.mem_append,ih,List.mem_cons]
    constructor
    · rintro (h | ⟨j,hj,hc⟩)
      · exact ⟨i,Or.inl rfl,h⟩
      · exact ⟨j,Or.inr hj,hc⟩
    · rintro ⟨j,hj,hc⟩
      rcases hj with h | h
      · subst j; exact Or.inl hc
      · exact Or.inr ⟨j,h,hc⟩

theorem emitted_exact {I : Type} (is : List I) (hi : ∀ i, i ∈ is)
    (c : Clause (R50Var I)) : c ∈ emitted is ↔ R50Extra I c := by
  constructor
  · intro hc
    rcases List.mem_cons.mp hc with he | hm
    · subst c; exact R50Extra.flags
    · obtain ⟨i,_,h⟩ := (emitGates_mem is c).mp hm
      simp only [gateClauses,List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with he | he | he
      · subst c; exact R50Extra.gateLeft i
      · subst c; exact R50Extra.gateRight i
      · subst c; exact R50Extra.gateForward i
  · intro hc
    cases hc with
    | flags => exact List.mem_cons.mpr (Or.inl rfl)
    | gateLeft i => exact List.mem_cons.mpr (Or.inr ((emitGates_mem is _).mpr ⟨i,hi i,by simp [gateClauses]⟩))
    | gateRight i => exact List.mem_cons.mpr (Or.inr ((emitGates_mem is _).mpr ⟨i,hi i,by simp [gateClauses]⟩))
    | gateForward i => exact List.mem_cons.mpr (Or.inr ((emitGates_mem is _).mpr ⟨i,hi i,by simp [gateClauses]⟩))

end RiemannR219

#print axioms RiemannR219.root_walk
#print axioms RiemannR219.lifted_connected
#print axioms RiemannR219.extra_clause_cover
#print axioms RiemannR219.misothy_r50_tree_decomposition
#print axioms RiemannR219.variable_list_length
#print axioms RiemannR219.clause_list_length
#print axioms RiemannR219.emitted_exact
