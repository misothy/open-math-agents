import R254
open scoped BigOperators
namespace RiemannR256
open RiemannR254

variable {H V X Y R : Type} [Fintype H] [Fintype V] [DecidableEq H] [DecidableEq V] [CommRing R]

abbrev Clause (X : Type) := List (X × Bool)

def sat (a : X → Bool) (c : Clause X) : Prop :=
  ∃ l ∈ c, a l.1 = l.2

def satCNF (a : X → Bool) (F : List (Clause X)) : Prop :=
  ∀ c ∈ F, sat a c

@[simp] theorem sat_nil (a : X → Bool) : ¬ sat a [] := by simp [sat]
@[simp] theorem sat_cons (a : X → Bool) (l : X × Bool) (c : Clause X) :
    sat a (l::c) ↔ a l.1 = l.2 ∨ sat a c := by
  constructor
  · rintro ⟨v,hv,he⟩
    rcases List.mem_cons.mp hv with rfl|hv
    · exact Or.inl he
    · exact Or.inr ⟨v,hv,he⟩
  · rintro (he|⟨v,hv,he⟩)
    · exact ⟨l,by simp,he⟩
    · exact ⟨v,List.mem_cons_of_mem _ hv,he⟩

@[simp] theorem satCNF_nil (a : X → Bool) : satCNF a [] := by simp [satCNF]
@[simp] theorem satCNF_cons (a : X → Bool) (c : Clause X) (F : List (Clause X)) :
    satCNF a (c::F) ↔ sat a c ∧ satCNF a F := by
  constructor
  · intro h
    exact ⟨h c (by simp),fun d hd => h d (List.mem_cons_of_mem _ hd)⟩
  · rintro ⟨hc,hF⟩ d hd
    rcases List.mem_cons.mp hd with rfl|hd
    · exact hc
    · exact hF d hd

def firstAt (a : X → Bool) (pre : List (Clause X)) (c : Clause X) : Prop :=
  satCNF a pre ∧ ¬ sat a c

theorem sat_append (a : X → Bool) (F G : List (Clause X)) :
    satCNF a (F ++ G) ↔ satCNF a F ∧ satCNF a G := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left _ hc),
      fun c hc => h c (List.mem_append_right _ hc)⟩
  · rintro ⟨hF,hG⟩ c hc
    rcases List.mem_append.mp hc with hc|hc
    · exact hF c hc
    · exact hG c hc

theorem sat_lift (a : Y → Bool) (f : X → Y) (c : Clause X) :
    sat a (c.map (fun l => (f l.1,l.2))) ↔ sat (fun x => a (f x)) c := by
  constructor
  · rintro ⟨l,hl,he⟩
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
    exact ⟨k,hk,he⟩
  · rintro ⟨l,hl,he⟩
    exact ⟨(f l.1,l.2),List.mem_map.mpr ⟨l,hl,rfl⟩,he⟩

theorem satCNF_lift (a : Y → Bool) (f : X → Y) (F : List (Clause X)) :
    satCNF a (F.map (fun c => c.map (fun l => (f l.1,l.2)))) ↔
      satCNF (fun x => a (f x)) F := by
  constructor
  · intro h c hc
    exact (sat_lift a f c).mp (h _ (List.mem_map.mpr ⟨c,hc,rfl⟩))
  · intro h c hc
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
    exact (sat_lift a f k).mpr (h k hk)

theorem sat_flatMap (a : Y → Bool) (l : List X) (F : X → List (Clause Y)) :
    satCNF a (l.flatMap F) ↔ ∀ i ∈ l, satCNF a (F i) := by
  constructor
  · intro h i hi c hc
    exact h c (List.mem_flatMap.mpr ⟨i,hi,hc⟩)
  · intro h c hc
    obtain ⟨i,hi,hc'⟩ := List.mem_flatMap.mp hc
    exact h i hi c hc'

inductive Var (H V : Type) where
  | u
  | hidden : H → Var H V
  | dual : H → Var H V
  | visible : V → Var H V

def val (u : Bool) (b d : H → Bool) (a : V → Bool) : Var H V → Bool
  | .u => u
  | .hidden h => b h
  | .dual h => d h
  | .visible i => a i

def pairClauses (h : H) : List (Clause (Var H V)) :=
  [[(.hidden h,true),(.dual h,true)],[(.hidden h,false),(.dual h,false)]]

def impClause (sel : V → H) (i : V) : List (Clause (Var H V)) :=
  [[(.hidden (sel i),false),(.visible i,true)]]

theorem pair_clause_iff (u : Bool) (b d : H → Bool) (a : V → Bool) (h : H) :
    satCNF (val u b d a) (pairClauses h) ↔ d h = !b h := by
  cases hb : b h <;> cases hd : d h <;> simp [pairClauses,val,hb,hd]

theorem imp_clause_iff (u : Bool) (b d : H → Bool) (a : V → Bool)
    (sel : V → H) (i : V) :
    satCNF (val u b d a) (impClause sel i) ↔ (b (sel i) = true → a i = true) := by
  cases hb : b (sel i) <;> cases ha : a i <;> simp [impClause,val,hb,ha]

noncomputable def preCNF (F : List (Clause H)) (sel : V → H) : List (Clause (Var H V)) :=
  ((F.map (fun c => c.map (fun l => (Var.hidden l.1,l.2)))) ++
    (Finset.univ.toList.flatMap pairClauses)) ++
    (Finset.univ.toList.flatMap (impClause sel))

def unit : Clause (Var H V) := [(.u,true)]

noncomputable def formula (F : List (Clause H)) (sel : V → H) :
    List (Clause (Var H V)) := preCNF F sel ++ [unit,[(.u,false)]]

theorem prefix_iff (F : List (Clause H)) (sel : V → H)
    (u : Bool) (b d : H → Bool) (a : V → Bool) :
    satCNF (val u b d a) (preCNF F sel) ↔
      satCNF b F ∧ d = (fun h => !b h) ∧ (∀ i, b (sel i) = true → a i = true) := by
  classical
  unfold preCNF
  rw [sat_append,sat_append,satCNF_lift,sat_flatMap,sat_flatMap]
  simp only [val, Finset.mem_toList, Finset.mem_univ, true_implies, pair_clause_iff, imp_clause_iff]
  constructor
  · rintro ⟨⟨hF,hd⟩,ha⟩
    exact ⟨hF,funext hd,ha⟩
  · rintro ⟨hF,hd,ha⟩
    exact ⟨⟨hF,fun i => congrFun hd i⟩,ha⟩

theorem first_unit_iff (F : List (Clause H)) (sel : V → H)
    (u : Bool) (b d : H → Bool) (a : V → Bool) :
    firstAt (val u b d a) (preCNF F sel) unit ↔
      u = false ∧ satCNF b F ∧ d = (fun h => !b h) ∧
        (∀ i, b (sel i) = true → a i = true) := by
  rw [firstAt,prefix_iff]
  cases u <;> simp [unit,val,and_assoc,and_comm,and_left_comm]

theorem contradictory_units (F : List (Clause H)) (sel : V → H)
    (u : Bool) (b d : H → Bool) (a : V → Bool) :
    ¬ satCNF (val u b d a) (formula F sel) := by
  unfold formula
  rw [sat_append]
  cases u <;> simp [unit,val]

theorem paired_weight (b : Bool) (t : R) :
    weight b t * weight (!b) t = t*(1-t) := by
  cases b <;> simp [weight] <;> ring

/-- Literal ordered-CNF coefficient of the first unit, evaluated with all
hidden and complementary variables set to t. The unit variable is omitted.
The four sums enumerate all assignments of the actual variable partition. -/
noncomputable def unitCoeff (F : List (Clause H)) (sel : V → H)
    (t : R) (x : V → R) : R := by
  classical
  exact ∑ u : Bool, ∑ b : H → Bool, ∑ d : H → Bool, ∑ a : V → Bool,
    if firstAt (val u b d a) (preCNF F sel) unit then
      (∏ h : H, weight (b h) t * weight (d h) t) *
        (∏ i : V, weight (a i) (x i)) else 0

noncomputable def enumerator (F : List (Clause H)) (sel : V → H) (x : V → R) : R := by
  classical
  exact ∑ b : H → Bool, if satCNF b F then
    ∏ i : V, if b (sel i) then x i else 1 else 0

theorem visible_factor (b : H → Bool) (sel : V → H) (x : V → R) (k : R) :
    (∑ a : V → Bool, if ∀ i, b (sel i) = true → a i = true then
      k*(∏ i : V, weight (a i) (x i)) else 0) =
      k * (∏ i : V, if b (sel i) then x i else 1) := by
  classical
  rw [← free_visible_sum (fun i => b (sel i)) x,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [gated_product]
  split_ifs <;> simp

theorem paired_unit_projection (F : List (Clause H)) (sel : V → H)
    (t : R) (x : V → R) :
    unitCoeff F sel t x = (t*(1-t))^(Fintype.card H) * enumerator F sel x := by
  classical
  unfold unitCoeff enumerator
  rw [Fintype.sum_bool,Finset.mul_sum]
  simp only [first_unit_iff]
  simp
  apply Finset.sum_congr rfl
  intro b hb
  by_cases hF : satCNF b F
  · rw [if_pos hF]
    simp only [hF,true_and]
    rw [Finset.sum_eq_single (fun h => !b h)]
    · simp only [true_and]
      have hp : (∏ h : H, weight (b h) t * weight (!(b h)) t) =
          (t*(1-t))^(Fintype.card H) := by
        simp [paired_weight]
      rw [hp]
      exact visible_factor b sel x _
    · intro d hd hn
      simp [hn]
    · simp
  · simp [hF]

theorem scaled_unit_projection (F : List (Clause H)) (sel : V → H)
    (t k : R) (x : V → R)
    (hk : k*(t*(1-t))^(Fintype.card H)=1) :
    k * unitCoeff F sel t x = enumerator F sel x := by
  rw [paired_unit_projection,← mul_assoc,hk,one_mul]

/-- Boolean gate definitions in CNF, with actual literal lists. -/
def andClauses (i j k : H) : List (Clause H) :=
  [[(i,false),(j,false),(k,true)],[(i,true),(k,false)],[(j,true),(k,false)]]
def orClauses (i j k : H) : List (Clause H) :=
  [[(i,true),(j,true),(k,false)],[(i,false),(k,true)],[(j,false),(k,true)]]
def notClauses (i k : H) : List (Clause H) :=
  [[(i,true),(k,true)],[(i,false),(k,false)]]
def copyClauses (i k : H) : List (Clause H) :=
  [[(i,false),(k,true)],[(i,true),(k,false)]]

theorem and_gate (a : H → Bool) (i j k : H) :
    satCNF a (andClauses i j k) ↔ a k = (a i && a j) := by
  cases hi : a i <;> cases hj : a j <;> cases hk : a k <;>
    simp [andClauses,hi,hj,hk]

theorem or_gate (a : H → Bool) (i j k : H) :
    satCNF a (orClauses i j k) ↔ a k = (a i || a j) := by
  cases hi : a i <;> cases hj : a j <;> cases hk : a k <;>
    simp [orClauses,hi,hj,hk]

theorem not_gate (a : H → Bool) (i k : H) :
    satCNF a (notClauses i k) ↔ a k = !a i := by
  cases hi : a i <;> cases hk : a k <;> simp [notClauses,hi,hk]

theorem copy_gate (a : H → Bool) (i k : H) :
    satCNF a (copyClauses i k) ↔ a k = a i := by
  cases hi : a i <;> cases hk : a k <;> simp [copyClauses,hi,hk]


/-- The actual clauses of a signed implication path, including the wrap edge
when the first literal is appended to the tail. -/
def holds (a : X → Bool) (l : X × Bool) : Prop := a l.1 = l.2
def link (l r : X × Bool) : Clause X := [(l.1,!l.2),r]
def pathCNF (l : X × Bool) : List (X × Bool) → List (Clause X)
  | [] => []
  | r::rs => link l r :: pathCNF r rs
def cycleCNF (l : X × Bool) (rs : List (X × Bool)) :=
  pathCNF l (rs ++ [l])

theorem link_iff (a : X → Bool) (l r : X × Bool) :
    sat a (link l r) ↔ (holds a l → holds a r) := by
  rcases l with ⟨i,b⟩
  cases b <;> cases hi : a i <;> simp [link,holds,hi]

theorem path_true (a : X → Bool) (l : X × Bool) (rs : List (X × Bool))
    (h : satCNF a (pathCNF l rs)) (ht : holds a l) :
    ∀ r ∈ rs, holds a r := by
  induction rs generalizing l with
  | nil => simp
  | cons r rs ih =>
    have hh : (holds a l → holds a r) ∧ satCNF a (pathCNF r rs) := by
      simpa [pathCNF,link_iff] using h
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact hh.1 ht
    · exact ih r hh.2 (hh.1 ht) v hv

theorem path_hit_end (a : X → Bool) (l e : X × Bool) (rs : List (X × Bool))
    (h : satCNF a (pathCNF l (rs ++ [e])))
    (hit : ∃ r ∈ l::rs, holds a r) : holds a e := by
  induction rs generalizing l with
  | nil =>
    have hh : holds a l → holds a e := by simpa [pathCNF,link_iff] using h
    obtain ⟨r,hr,ht⟩ := hit
    have he : r=l := by simpa using hr
    subst r
    exact hh ht
  | cons r rs ih =>
    have hh : (holds a l → holds a r) ∧ satCNF a (pathCNF r (rs ++ [e])) := by
      simpa [pathCNF,link_iff] using h
    obtain ⟨v,hv,ht⟩ := hit
    apply ih r hh.2
    rcases List.mem_cons.mp hv with rfl|hv
    · exact ⟨r,by simp,hh.1 ht⟩
    · exact ⟨v,hv,ht⟩

theorem path_sat_of_equal (a : X → Bool) (l : X × Bool) (rs : List (X × Bool))
    (h : ∀ r ∈ rs, holds a r ↔ holds a l) : satCNF a (pathCNF l rs) := by
  induction rs generalizing l with
  | nil => simp [pathCNF]
  | cons r rs ih =>
    have hr := h r (by simp)
    rw [pathCNF,satCNF_cons,link_iff]
    refine ⟨hr.mpr,ih r ?_⟩
    intro v hv
    exact (h v (List.mem_cons_of_mem _ hv)).trans hr.symm

theorem signed_cycle_iff (a : X → Bool) (l : X × Bool) (rs : List (X × Bool)) :
    satCNF a (cycleCNF l rs) ↔ ∀ r ∈ rs, holds a r ↔ holds a l := by
  constructor
  · intro h r hr
    constructor
    · intro ht
      exact path_hit_end a l l rs h ⟨r,List.mem_cons_of_mem _ hr,ht⟩
    · intro ht
      exact path_true a l (rs++[l]) h ht r (List.mem_append_left _ hr)
  · intro h
    apply path_sat_of_equal
    intro r hr
    rcases List.mem_append.mp hr with hr|hr
    · exact h r hr
    · have he : r=l := by simpa using hr
      subst r
      rfl

end RiemannR256
#print axioms RiemannR256.sat_append
#print axioms RiemannR256.sat_lift
#print axioms RiemannR256.satCNF_lift
#print axioms RiemannR256.sat_flatMap
#print axioms RiemannR256.pair_clause_iff
#print axioms RiemannR256.imp_clause_iff
#print axioms RiemannR256.prefix_iff
#print axioms RiemannR256.first_unit_iff
#print axioms RiemannR256.contradictory_units
#print axioms RiemannR256.paired_weight
#print axioms RiemannR256.visible_factor
#print axioms RiemannR256.paired_unit_projection
#print axioms RiemannR256.scaled_unit_projection
#print axioms RiemannR256.and_gate
#print axioms RiemannR256.or_gate
#print axioms RiemannR256.not_gate
#print axioms RiemannR256.copy_gate

#print axioms RiemannR256.sat_nil
#print axioms RiemannR256.sat_cons
#print axioms RiemannR256.satCNF_nil
#print axioms RiemannR256.satCNF_cons
#print axioms RiemannR256.link_iff
#print axioms RiemannR256.path_true
#print axioms RiemannR256.path_hit_end
#print axioms RiemannR256.path_sat_of_equal
#print axioms RiemannR256.signed_cycle_iff
