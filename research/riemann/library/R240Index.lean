import R240

namespace RiemannR240Index
open RiemannR239 (Tree root Valid leaves fold replace replaceCost replace_valid cache_exact)
open RiemannR240 (Matrix multiply identity action cached_padded_dp)

/-- A path locates one leaf, with exactly the ordered prefix and suffix
on either side of that leaf. -/
inductive Located {K : Type} : List Bool → Tree K → List K → K → List K → Prop
  | here (a : K) : Located [] (.leaf a) [] a []
  | left {ps : List Bool} {l : Tree K} {pre : List K} {old : K} {post : List K}
      (x : K) (r : Tree K) (h : Located ps l pre old post) :
      Located (false::ps) (.node x l r) pre old (post ++ leaves r)
  | right {ps : List Bool} {r : Tree K} {pre : List K} {old : K} {post : List K}
      (x : K) (l : Tree K) (h : Located ps r pre old post) :
      Located (true::ps) (.node x l r) (leaves l ++ pre) old post

theorem located_leaves {K : Type} {ps : List Bool} {t : Tree K}
    {pre : List K} {old : K} {post : List K} (h : Located ps t pre old post) :
    leaves t = pre ++ old::post := by
  induction h with
  | here a => rfl
  | left x r h ih => simp [leaves,ih,List.append_assoc]
  | right x l h ih => simp [leaves,ih,List.append_assoc]

theorem located_replace {K : Type} (mul : K → K → K) (v : K)
    {ps : List Bool} {t : Tree K} {pre : List K} {old : K} {post : List K}
    (h : Located ps t pre old post) :
    leaves (replace mul v ps t) = pre ++ v::post := by
  induction h with
  | here a => rfl
  | left x r h ih => simp [replace,leaves,ih,List.append_assoc]
  | right x l h ih => simp [replace,leaves,ih,List.append_assoc]

theorem located_cost {K : Type} {ps : List Bool} {t : Tree K}
    {pre : List K} {old : K} {post : List K} (h : Located ps t pre old post) :
    replaceCost ps t = ps.length := by
  induction h with
  | here a => rfl
  | left x r h ih => simp [replaceCost,ih,Nat.add_comm]
  | right x l h ih => simp [replaceCost,ih,Nat.add_comm]

def Perfect {K : Type} : Nat → Tree K → Prop
  | 0, .leaf _ => True
  | 0, .node .. => False
  | _+1, .leaf _ => False
  | d+1, .node _ l r => Perfect d l ∧ Perfect d r

def pathIndex : List Bool → Nat
  | [] => 0
  | false::ps => pathIndex ps
  | true::ps => 2^ps.length + pathIndex ps

theorem perfect_count {K : Type} (d : Nat) (t : Tree K) (h : Perfect d t) :
    (leaves t).length = 2^d := by
  induction d generalizing t with
  | zero =>
    cases t with
    | leaf a => rfl
    | node a l r => exact False.elim h
  | succ d ih =>
    cases t with
    | leaf a => exact False.elim h
    | node a l r =>
      change Perfect d l ∧ Perfect d r at h
      simp only [leaves,List.length_append,ih l h.1,ih r h.2,Nat.pow_succ]
      omega

/-- All full-length paths in a perfect tree locate a leaf at precisely
the binary index encoded by the path. -/
theorem perfect_located {K : Type} (ps : List Bool) (t : Tree K)
    (h : Perfect ps.length t) :
    ∃ pre old post, Located ps t pre old post ∧ pre.length = pathIndex ps := by
  induction ps generalizing t with
  | nil =>
    cases t with
    | leaf a => exact ⟨[],a,[],Located.here a,rfl⟩
    | node a l r => exact False.elim h
  | cons p ps ih =>
    cases t with
    | leaf a => exact False.elim h
    | node a l r =>
      change Perfect ps.length l ∧ Perfect ps.length r at h
      cases p
      · obtain ⟨pre,old,post,hl,hi⟩ := ih l h.1
        exact ⟨pre,old,post++leaves r,Located.left a r hl,hi⟩
      · obtain ⟨pre,old,post,hr,hi⟩ := ih r h.2
        refine ⟨leaves l++pre,old,post,Located.right a l hr,?_⟩
        simp [pathIndex,perfect_count ps.length l h.1,hi]

/-- A real leaf replacement preserves the unaffected ordered entries,
the aggregate invariant, and the exact logarithmic update cost. -/
theorem perfect_update {K : Type} (mul : K → K → K) (v : K)
    (ps : List Bool) (t : Tree K) (h : Perfect ps.length t) (hv : Valid mul t) :
    ∃ pre old post,
      leaves t = pre ++ old::post ∧
      leaves (replace mul v ps t) = pre ++ v::post ∧
      pre.length = pathIndex ps ∧
      Valid mul (replace mul v ps t) ∧
      replaceCost ps t = ps.length := by
  obtain ⟨pre,old,post,hl,hi⟩ := perfect_located ps t h
  exact ⟨pre,old,post,located_leaves hl,located_replace mul v hl,hi,
    replace_valid mul v ps t hv,located_cost hl⟩

end RiemannR240Index

#print axioms RiemannR240Index.located_replace
#print axioms RiemannR240Index.located_cost
#print axioms RiemannR240Index.perfect_count
#print axioms RiemannR240Index.perfect_located
#print axioms RiemannR240Index.perfect_update
