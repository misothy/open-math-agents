import Mathlib

/-! Signed affine expansion for independently ordered read-once
width-two programs. The ring may have characteristic two. No division
or positivity is used. -/
namespace RiemannR244
variable {I R : Type*} [CommRing R]

def bit (b : Bool) : R := if b then 1 else 0
abbrev Layer (I : Type*) := I × (Bool → Bool → Bool)
abbrev Factor (I R : Type*) := I × (Bool → R)

def slope (l : Layer I) : Factor I R :=
  (l.1, fun v => bit (l.2 v true) - bit (l.2 v false))
def intercept (l : Layer I) : Factor I R :=
  (l.1, fun v => bit (l.2 v false))

theorem affine (l : Layer I) (v z : Bool) :
    bit (R:=R) (l.2 v z) =
      (slope (R:=R) l).2 v * bit z + (intercept (R:=R) l).2 v := by
  cases z <;> simp [bit,slope,intercept]

structure Term (I R : Type*) where
  c : R
  fs : List (Factor I R)

def factorValue (x : I → Bool) (f : Factor I R) : R := f.2 (x f.1)
def termValue (x : I → Bool) (t : Term I R) : R :=
  t.c * (t.fs.map (factorValue x)).prod
def total (x : I → Bool) (ts : List (Term I R)) : R :=
  (ts.map (termValue x)).sum

def advance (l : Layer I) (t : Term I R) : Term I R :=
  ⟨t.c,slope l :: t.fs⟩
def newTerm (l : Layer I) : Term I R := ⟨1,[intercept l]⟩
def next (l : Layer I) (ts : List (Term I R)) : List (Term I R) :=
  ts.map (advance l) ++ [newTerm l]

theorem advance_value (x : I → Bool) (l : Layer I) (t : Term I R) :
    termValue x (advance l t) = factorValue x (slope l) * termValue x t := by
  simp [advance,termValue]
  ring

theorem advance_total (x : I → Bool) (l : Layer I) (ts : List (Term I R)) :
    total x (ts.map (advance l)) = factorValue x (slope l) * total x ts := by
  induction ts with
  | nil => simp [total]
  | cons t ts ih =>
    simp only [List.map_cons,total,List.sum_cons] at *
    rw [advance_value,ih]
    ring

theorem next_total (x : I → Bool) (l : Layer I) (ts : List (Term I R)) :
    total x (next l ts) = factorValue x (slope l) * total x ts +
      factorValue x (intercept l) := by
  unfold next
  change ((ts.map (advance l) ++ [newTerm l]).map (termValue x)).sum = _
  rw [List.map_append,List.sum_append]
  change total x (ts.map (advance l)) + _ = _
  rw [advance_total]
  simp [newTerm,termValue]

def run (x : I → Bool) : List (Layer I) → Bool → Bool
  | [],z => z
  | l::ls,z => run x ls (l.2 (x l.1) z)

def compile : List (Layer I) → List (Term I R) → List (Term I R)
  | [],ts => ts
  | l::ls,ts => compile ls (next l ts)

def expand (ls : List (Layer I)) (z : Bool) : List (Term I R) :=
  compile ls [⟨bit z,[]⟩]

theorem compile_exact (x : I → Bool) (ls : List (Layer I))
    (ts : List (Term I R)) (z : Bool) (h : total x ts = bit z) :
    total x (compile ls ts) = bit (run x ls z) := by
  induction ls generalizing ts z with
  | nil => exact h
  | cons l ls ih =>
    apply ih (next l ts) (l.2 (x l.1) z)
    rw [next_total,h]
    exact (affine l (x l.1) z).symm

theorem expand_exact (x : I → Bool) (ls : List (Layer I)) (z : Bool) :
    total x (expand (R:=R) ls z) = bit (run x ls z) := by
  apply compile_exact
  simp [total,termValue]

theorem compile_length (ls : List (Layer I)) (ts : List (Term I R)) :
    (compile ls ts).length = ts.length + ls.length := by
  induction ls generalizing ts with
  | nil => simp [compile]
  | cons l ls ih => simp [compile,ih,next]; omega

theorem expand_length (ls : List (Layer I)) (z : Bool) :
    (expand (R:=R) ls z).length = ls.length+1 := by
  rw [expand,compile_length]
  simp [Nat.add_comm]

def join (s t : Term I R) : Term I R := ⟨s.c*t.c,s.fs++t.fs⟩
def cross (ss ts : List (Term I R)) : List (Term I R) :=
  ss.flatMap (fun s => ts.map (join s))

theorem join_value (x : I → Bool) (s t : Term I R) :
    termValue x (join s t) = termValue x s * termValue x t := by
  simp [join,termValue,List.prod_append]
  ring

theorem join_total (x : I → Bool) (s : Term I R) (ts : List (Term I R)) :
    total x (ts.map (join s)) = termValue x s * total x ts := by
  induction ts with
  | nil => simp [total]
  | cons t ts ih =>
    simp only [List.map_cons,total,List.sum_cons] at *
    rw [join_value,ih]
    ring

theorem cross_exact (x : I → Bool) (ss ts : List (Term I R)) :
    total x (cross ss ts) = total x ss * total x ts := by
  induction ss with
  | nil => simp [cross,total]
  | cons s ss ih =>
    change total x (ts.map (join s) ++ cross ss ts) = _
    have h : ∀ a b : List (Term I R), total x (a++b) = total x a+total x b :=
      fun a b => by simp [total,List.sum_append]
    rw [h,join_total,ih]
    simp only [total,List.map_cons,List.sum_cons]
    ring

theorem cross_length (ss ts : List (Term I R)) :
    (cross ss ts).length = ss.length * ts.length := by
  induction ss with
  | nil => simp [cross]
  | cons s ss ih =>
    change (ts.map (join s) ++ cross ss ts).length = _
    simp [ih,Nat.succ_mul,Nat.add_comm]

abbrev Program (I : Type*) := List (Layer I) × Bool
def multi : List (Program I) → List (Term I R)
  | [] => [⟨1,[]⟩]
  | p::ps => cross (expand p.1 p.2) (multi ps)

theorem multi_exact (x : I → Bool) (ps : List (Program I)) :
    total x (multi (R:=R) ps) = (ps.map (fun p => bit (run x p.1 p.2))).prod := by
  induction ps with
  | nil => simp [multi,total,termValue]
  | cons p ps ih =>
    simp only [multi,cross_exact,expand_exact,ih,List.map_cons,List.prod_cons]

theorem multi_length (ps : List (Program I)) :
    (multi (R:=R) ps).length = (ps.map (fun p => p.1.length+1)).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [multi,cross_length,expand_length,ih]

/-- Compile all local factors belonging to a variable into one scalar.
Repeated factors across different programs are intentionally multiplied. -/
def localFactor [DecidableEq I] (fs : List (Factor I R)) (i : I) (v : Bool) : R :=
  (fs.map (fun f => if f.1=i then f.2 v else 1)).prod

def orderProd (vs : List I) (f : I → R) : R := (vs.map f).prod

theorem order_mul (vs : List I) (f g : I → R) :
    orderProd vs (fun i => f i*g i) = orderProd vs f * orderProd vs g := by
  induction vs with
  | nil => simp [orderProd]
  | cons v vs ih =>
    simp only [orderProd,List.map_cons,List.prod_cons] at *
    rw [ih]
    ring

theorem order_ones (vs : List I) (f : I → R) (h : ∀ i ∈ vs, f i=1) :
    orderProd vs f=1 := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [orderProd,List.map_cons,List.prod_cons] at *
    rw [h v (by simp),ih (fun i hi => h i (by simp [hi])),one_mul]

theorem single_factor [DecidableEq I] (vs : List I) (hn : vs.Nodup)
    (x : I → Bool) (f : Factor I R) (hf : f.1 ∈ vs) :
    orderProd vs (fun i => if f.1=i then f.2 (x i) else 1) = factorValue x f := by
  induction vs with
  | nil => simp at hf
  | cons v vs ih =>
    obtain ⟨hnot,hn'⟩ := List.nodup_cons.mp hn
    by_cases h : f.1=v
    · have he : orderProd vs (fun i => if f.1=i then f.2 (x i) else 1) = 1 :=
        order_ones _ _ (fun i hi => if_neg (fun e => hnot (h ▸ e ▸ hi)))
      change (if f.1=v then f.2 (x v) else 1) *
        orderProd vs (fun i => if f.1=i then f.2 (x i) else 1) = _
      rw [if_pos h,he,mul_one]
      simp [factorValue,h]
    · have hm : f.1 ∈ vs := (List.mem_cons.mp hf).resolve_left h
      change (if f.1=v then f.2 (x v) else 1) *
        orderProd vs (fun i => if f.1=i then f.2 (x i) else 1) = _
      rw [if_neg h,one_mul,ih hn' hm]

/-- No ordering-alignment premise: any duplicate-free variable order
covering the factors gives exactly the original scalar product. -/
theorem arbitrary_alignment [DecidableEq I] (vs : List I) (hn : vs.Nodup)
    (fs : List (Factor I R)) (h : ∀ f ∈ fs, f.1 ∈ vs) (x : I → Bool) :
    orderProd vs (fun i => localFactor fs i (x i)) =
      (fs.map (factorValue x)).prod := by
  induction fs with
  | nil => simp [localFactor,order_ones vs (fun _ => (1:R)) (by simp)]
  | cons f fs ih =>
    change orderProd vs (fun i => (if f.1=i then f.2 (x i) else 1)*localFactor fs i (x i)) =
      factorValue x f * (fs.map (factorValue x)).prod
    rw [order_mul,single_factor vs hn x f (h f (by simp)),
      ih (fun g hg => h g (by simp [hg]))]

/-- Actual common assignment enumeration, using the B order. -/
def put [DecidableEq I] (x : I → Bool) (i : I) (b : Bool) : I → Bool :=
  fun j => if j=i then b else x j
def assignments [DecidableEq I] : List I → List (I → Bool)
  | [] => [fun _ => false]
  | i::is => (assignments is).map (fun x => put x i false) ++
      (assignments is).map (fun x => put x i true)
def bitLists : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (bitLists n).map (List.cons false) ++ (bitLists n).map (List.cons true)

theorem put_bits [DecidableEq I] (vs : List I) (i : I) (hi : i ∉ vs)
    (x : I → Bool) (b : Bool) :
    vs.map (put x i b) = vs.map x := by
  apply List.map_congr_left
  intro j hj
  exact if_neg (fun e => hi (e ▸ hj))

theorem assignment_bits [DecidableEq I] (vs : List I) (hn : vs.Nodup) :
    (assignments vs).map (fun x => vs.map x) = bitLists vs.length := by
  induction vs with
  | nil => rfl
  | cons i vs ih =>
    obtain ⟨hi,hn'⟩ := List.nodup_cons.mp hn
    have hh (b : Bool) :
        ((assignments vs).map (fun x => put x i b)).map (fun x => (i::vs).map x) =
          (bitLists vs.length).map (List.cons b) := by
      rw [← ih hn',List.map_map,List.map_map]
      apply List.map_congr_left
      intro x _
      simp [Function.comp_def,put,put_bits vs i hi x b]
    simp only [assignments,List.map_append,List.length_cons,bitLists]
    rw [hh false,hh true]

theorem assignments_cover [DecidableEq I] (vs : List I) (x : I → Bool) :
    ∃ y ∈ assignments vs, ∀ i ∈ vs, y i=x i := by
  induction vs with
  | nil => exact ⟨fun _ => false,by simp [assignments],by simp⟩
  | cons i vs ih =>
    obtain ⟨y,hy,he⟩ := ih
    refine ⟨put y i (x i),?_,?_⟩
    · cases h : x i <;> simp only [assignments,h,List.mem_append,List.mem_map]
      · exact Or.inl ⟨y,hy,rfl⟩
      · exact Or.inr ⟨y,hy,rfl⟩
    · intro j hj
      by_cases h : j=i
      · simp [put,h]
      · have hm : j ∈ vs := (List.mem_cons.mp hj).resolve_left h
        simp [put,h,he j hm]

theorem assignments_complete [DecidableEq I] (vs : List I)
    (h : ∀ i : I, i ∈ vs) (x : I → Bool) : x ∈ assignments vs := by
  obtain ⟨y,hy,he⟩ := assignments_cover vs x
  have hh : y=x := funext (fun i => he i (h i))
  rwa [hh] at hy

/-- Natural weighted counting over any commutative ring, including rings
of characteristic two, with no division. The B acceptance/weight factor
may be arbitrary here; its ordered matrix evaluator is a separate step. -/
theorem weighted_multi (xs : List (I → Bool)) (ps : List (Program I))
    (W : (I → Bool) → R) :
    (xs.map (fun x => W x * (ps.map (fun p => bit (run x p.1 p.2))).prod)).sum =
      (xs.map (fun x => W x * total x (multi (R:=R) ps))).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [multi_exact]

end RiemannR244

#print axioms RiemannR244.affine
#print axioms RiemannR244.compile_exact
#print axioms RiemannR244.expand_exact
#print axioms RiemannR244.expand_length
#print axioms RiemannR244.cross_exact
#print axioms RiemannR244.multi_exact
#print axioms RiemannR244.multi_length
#print axioms RiemannR244.arbitrary_alignment
#print axioms RiemannR244.assignment_bits
#print axioms RiemannR244.assignments_complete
#print axioms RiemannR244.weighted_multi
