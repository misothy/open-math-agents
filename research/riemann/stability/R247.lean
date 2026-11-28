import R243

namespace RiemannR247
open Finset RiemannR243
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def u (K : ℝ) (m : ℕ) : ℝ := 1-(m:ℝ)*K/cSize (F:=F)
def star (K : ℝ) (m : ℕ) (r : F) : ℝ :=
  if r=0 then 1-K/u (F:=F) K m else (K/cSize (F:=F))/u (F:=F) K m

theorem c_one : 1  ≤  cSize (F:=F) := by
  unfold cSize
  exact_mod_cast Nat.one_le_of_lt (Finset.card_pos.mpr ⟨(1:F),by simp [one_ne_zero]⟩)

theorem u_pos {K : ℝ} (hK : 0  ≤  K) {m : ℕ} (h : K  ≤  u (F:=F) K m) :
    0 < u (F:=F) K m := by
  by_cases hz : K=0
  · simp [u,hz]
  · exact lt_of_lt_of_le (lt_of_le_of_ne hK (Ne.symm hz)) h

theorem u_step (K : ℝ) (m : ℕ) :
    u (F:=F) K (m+1) = u (F:=F) K m-K/cSize (F:=F) := by
  simp only [u,Nat.cast_succ,add_mul,add_div,one_mul]
  ring

theorem star_nonneg {K : ℝ} (hK : 0  ≤  K) {m : ℕ}
    (h : K  ≤  u (F:=F) K m) (r : F) : 0  ≤  star K m r := by
  have hp := u_pos hK h
  by_cases hr : r=0
  · rw [star,if_pos hr]
    exact sub_nonneg.mpr ((div_le_iff₀ hp).2 (by simpa using h))
  · simp [star,hr,div_nonneg hK cSize_pos.le,div_nonneg (div_nonneg hK cSize_pos.le) hp.le]

theorem star_sum {K : ℝ} {m : ℕ} (hp : 0 < u (F:=F) K m) :
    (∑ r : F, star K m r)=1 := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0:F))]
  have he : (∑ r ∈ Finset.univ.erase (0:F), star K m r) =
      cSize (F:=F)*((K/cSize (F:=F))/u (F:=F) K m) := by
    calc
      _ = ∑ _r ∈ Finset.univ.erase (0:F), (K/cSize (F:=F))/u (F:=F) K m :=
        Finset.sum_congr rfl (fun r hr => by simp [star,(Finset.mem_erase.mp hr).1])
      _ = _ := by simp [cSize]
  rw [he,star,if_pos rfl]
  field_simp [cSize_pos.ne',hp.ne'] <;> ring

theorem star_weight {K : ℝ} {m : ℕ} (hp : 0 < u (F:=F) K m)
    {r : F} (hr : r  ≠  0) :
    star K m r * u (F:=F) K m = K/cSize (F:=F) := by
  rw [star,if_neg hr,div_mul_cancel₀ _ hp.ne']

theorem uniform_peak (w : F → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hw : ∀ r, r ≠ 0 → w r=a) : peak w=a := by
  apply le_antisymm
  · unfold peak weight
    split
    · exact ha
    · rename_i h
      exact (hw _ h).le
  · simpa only [hw 1 one_ne_zero] using weight_le_peak w 1 one_ne_zero

def canonical (K : ℝ) : (m : ℕ) → Tree F m
  | 0 => .leaf
  | m+1 => .node (star K m) (fun _ => canonical K m)

/-- Real-probability attaining schedule, including zero rigidity and
the boundary where the initial midpoint has zero mass. -/
theorem canonical_exact {K : ℝ} (hK : 0 ≤ K) (m : ℕ)
    (h : ∀ j < m, K ≤ u (F:=F) K j) :
    Valid (canonical (F:=F) K m) ∧ RigidAt K (canonical (F:=F) K m) ∧
      score (canonical (F:=F) K m)=u (F:=F) K m := by
  induction m with
  | zero => simp [canonical,Valid,RigidAt,score,u]
  | succ m ih =>
    have hU := h m (Nat.lt_succ_self m)
    have hp := u_pos hK hU
    obtain ⟨hv,hr,hs⟩ := ih (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self m)))
    have hw : ∀ r : F, r ≠ 0 → star K m r * score (canonical (F:=F) K m)=K/cSize (F:=F) := by
      intro r hne
      rw [hs,star_weight hp hne]
    have hfirst : firstCost (star (F:=F) K m) (fun _ => canonical K m)=K := by
      unfold firstCost
      calc
        _ = ∑ _r ∈ Finset.univ.erase (0:F), K/cSize (F:=F) :=
          Finset.sum_congr rfl (fun r hr => hw r (Finset.mem_erase.mp hr).1)
        _ = cSize (F:=F)*(K/cSize (F:=F)) := by simp [cSize]
        _ = K := by field_simp [cSize_pos.ne']
    have hpeak : peak (fun r : F => star K m r * score (canonical (F:=F) K m))=K/cSize (F:=F) :=
      uniform_peak _ _ (div_nonneg hK cSize_pos.le) hw
    refine ⟨⟨star_nonneg hK hU,star_sum hp,fun _ => hv⟩,⟨hfirst.ge,fun _ _ => hr⟩,?_⟩
    change (∑ r : F, star K m r * score (canonical (F:=F) K m)) -
      peak (fun r : F => star K m r * score (canonical (F:=F) K m)) = _
    rw [hpeak,← Finset.sum_mul,star_sum hp,one_mul,hs,u_step]

theorem feasible_all {K : ℝ} (hK : 0 ≤ K) {m : ℕ}
    (h : K ≤ cSize (F:=F)/(cSize (F:=F)+(m:ℝ))) :
    ∀ j < m+1, K ≤ u (F:=F) K j := by
  intro j hj
  have hcp : 0<cSize (F:=F) := cSize_pos
  have hm := (le_div_iff₀ (by positivity : 0<cSize (F:=F)+(m:ℝ))).1 h
  have hle : (j:ℝ)  ≤  (m:ℝ) := by exact_mod_cast Nat.le_of_lt_succ hj
  have hjm : K*(j:ℝ) ≤ K*(m:ℝ) := mul_le_mul_of_nonneg_left hle hK
  unfold u
  have hsum : (j:ℝ)*K  ≤  (1-K)*cSize (F:=F) := by nlinarith
  have hd := (div_le_iff₀ hcp).2 hsum
  linarith

theorem canonical_actual (h2 : (2:F) ≠ 0) {K : ℝ} (hK : 0 ≤ K) (m : ℕ)
    (h : K ≤ cSize (F:=F)/(cSize (F:=F)+(m:ℝ))) (δ : F) (hd : δ ≠ 0) :
    Valid (canonical (F:=F) K (m+1)) ∧
    (∀ p : Plan F (m+1), K*deviation (canonical K (m+1)) p 0 ≤ risk (canonical K (m+1)) p 0) ∧
    (∀ p : Plan F (m+1), u (F:=F) K (m+1) ≤ risk (canonical K (m+1)) p δ) ∧
    ∃ p : Plan F (m+1), risk (canonical K (m+1)) p δ=u (F:=F) K (m+1) := by
  have ha := feasible_all hK h
  obtain ⟨hv,hr,hs⟩ := canonical_exact hK (m+1) ha
  have h1 : K ≤ 1 := by simpa [u] using ha 0 (Nat.zero_lt_succ m)
  obtain ⟨hl,⟨p,hp⟩⟩ := exact_rejection h2 (canonical K (m+1)) hv δ hd
  refine ⟨hv,fun p => rigidity_sufficient h2 h1 _ hv hr p,?_,p, hp.trans hs⟩
  intro p
  rw [← hs]
  exact hl p

def excess {m : ℕ} (K : ℝ) (μ : F → ℝ) (child : F → Tree F m) : ℝ :=
  peak (fun r => μ r*score (child r))-K/cSize (F:=F)

def tv {A : Type*} [Fintype A] (p q : A → ℝ) : ℝ :=
  ∑ r, max (p r-q r) 0

theorem tv_nonneg {A : Type*} [Fintype A] (p q : A → ℝ) : 0 ≤ tv p q :=
  Finset.sum_nonneg (fun _ _ => le_max_right _ _)

theorem tv_half_abs {A : Type*} [Fintype A] (p q : A → ℝ)
    (h : (∑ r,p r)=(∑ r,q r)) : tv p q=(∑ r, |p r-q r|)/2 := by
  have he : ∀ r, 2*max (p r-q r) 0=|p r-q r|+(p r-q r) := by
    intro r
    by_cases hr : q r ≤ p r
    · rw [max_eq_left (sub_nonneg.mpr hr),abs_of_nonneg (sub_nonneg.mpr hr)]
      ring
    · have hneg := sub_nonpos.mpr (le_of_not_ge hr)
      rw [max_eq_right hneg,abs_of_nonpos hneg]
      ring
  unfold tv
  have hh : 2*(∑ r,max (p r-q r) 0)=(∑ r,|p r-q r|) := by
    rw [Finset.mul_sum]
    simp_rw [he]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,h,sub_self,add_zero]
  linarith

theorem excess_nonneg {m : ℕ} (K : ℝ) (μ : F → ℝ) (child : F → Tree F m)
    (hr : RigidAt K (.node μ child)) : 0 ≤ excess K μ child := by
  unfold excess
  apply sub_nonneg.mpr
  apply (div_le_iff₀ cSize_pos).2
  simpa [mul_comm] using hr.1.trans (first_le_peak μ child)

theorem child_deficit_mass {K : ℝ} (hK : 0 ≤ K) {m : ℕ}
    (μ : F → ℝ) (child : F → Tree F m)
    (hv : Valid (.node μ child)) (hr : RigidAt K (.node μ child)) (r : F) :
    0 ≤ μ r*deficit K (child r) := by
  by_cases hp : 0<μ r
  · exact mul_nonneg hp.le (deficit_nonneg hK _ (hv.2.2 r) (hr.2 r hp))
  · have hz : μ r=0 := le_antisymm (le_of_not_gt hp) (hv.1 r)
    simp [hz]

theorem scaled_midpoint {K : ℝ} (hK : 0 ≤ K) {m : ℕ}
    (μ : F → ℝ) (child : F → Tree F m)
    (hv : Valid (.node μ child)) (hr : RigidAt K (.node μ child)) :
    μ 0*u (F:=F) K m  ≤  u (F:=F) K m-K := by
  let U := u (F:=F) K m
  have he : ∀ r, μ r*score (child r)+μ r*deficit K (child r)=μ r*U := by
    intro r
    unfold deficit U u
    ring
  have hC : K ≤ ∑ r ∈ Finset.univ.erase (0:F), μ r*U := by
    apply hr.1.trans
    unfold firstCost
    apply Finset.sum_le_sum
    intro r _
    linarith [he r,child_deficit_mass hK μ child hv hr r]
  have hs : (∑ r ∈ Finset.univ.erase (0:F), μ r*U)+μ 0*U=U := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ _),← Finset.sum_mul,hv.2.1,one_mul]
  change μ 0*U ≤ U-K
  linarith

/-- Sharp local inequality in actual game variables. All zero-probability
children are allowed, even if they violate the rigidity bound. -/
theorem local_tv {K : ℝ} (hK : 0 ≤ K) {m : ℕ}
    (μ : F → ℝ) (child : F → Tree F m)
    (hv : Valid (.node μ child)) (hr : RigidAt K (.node μ child))
    (hU : K ≤ u (F:=F) K m) :
    u (F:=F) K m * tv μ (star K m)  ≤ 
      cSize (F:=F)*excess K μ child + ∑ r, μ r*deficit K (child r) := by
  let U := u (F:=F) K m
  let e := excess K μ child
  have hp : 0<U := u_pos hK hU
  have hen : 0 ≤ e := excess_nonneg K μ child hr
  have hn := child_deficit_mass hK μ child hv hr
  have hmid : μ (0:F) ≤ star K m (0:F) := by
    have hh := scaled_midpoint hK μ child hv hr
    change μ 0*U ≤ U-K at hh
    have hdiv : μ (0:F) ≤ (U-K)/U := (le_div_iff₀ hp).2 hh
    have he : (U-K)/U=1-K/U := by rw [sub_div,div_self hp.ne']
    rw [he] at hdiv
    simpa only [star,if_pos (show (0:F)=0 from rfl),if_true] using hdiv
  have hpoint : ∀ r : F, r ≠ 0 → U*max (μ r-star K m r) 0 ≤ e+μ r*deficit K (child r) := by
    intro r hne
    have hw := weight_le_peak (fun r => μ r*score (child r)) r hne
    have hs := star_weight (K:=K) (m:=m) hp hne
    have hd : U*(μ r-star K m r) =
        μ r*score (child r)-K/cSize (F:=F)+μ r*deficit K (child r) := by
      change _ = _ - _ + μ r*(U-score (child r))
      have hh : star K m r*U=K/cSize (F:=F) := hs
      linear_combination -hh
    rcases le_total (μ r-star K m r) 0 with h | h
    · rw [max_eq_right h,mul_zero]
      exact add_nonneg hen (hn r)
    · rw [max_eq_left h,hd]
      unfold e excess
      linarith
  change U*tv μ (star K m) ≤ cSize (F:=F)*e+∑ r, μ r*deficit K (child r)
  unfold tv
  have hz : max (μ (0:F)-star K m (0:F)) (0:ℝ)=0 :=
    max_eq_right (sub_nonpos.mpr hmid)
  have hsum : (∑ r : F, max (μ r-star K m r) (0:ℝ)) =
      ∑ r ∈ Finset.univ.erase (0:F), max (μ r-star K m r) (0:ℝ) := by
    calc
      _ = (∑ r ∈ Finset.univ.erase (0:F), max (μ r-star K m r) (0:ℝ)) +
        max (μ (0:F)-star K m (0:F)) (0:ℝ) :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ (0:F))).symm
      _ = _ := by rw [hz,add_zero]
  rw [hsum,Finset.mul_sum]
  calc
    _  ≤  ∑ r ∈ Finset.univ.erase (0:F), (e+μ r*deficit K (child r)) :=
      Finset.sum_le_sum (fun r hr => hpoint r (Finset.mem_erase.mp hr).1)
    _ = cSize (F:=F)*e + ∑ r ∈ Finset.univ.erase (0:F), μ r*deficit K (child r) := by
      rw [Finset.sum_add_distrib]
      simp [cSize]
    _  ≤  _ := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0:F))]
      linarith [hn 0]

theorem local_tv_deficit {K : ℝ} (hK : 0 ≤ K) {m : ℕ}
    (μ : F → ℝ) (child : F → Tree F m)
    (hv : Valid (.node μ child)) (hr : RigidAt K (.node μ child))
    (hU : K ≤ u (F:=F) K m) :
    tv μ (star K m)  ≤  cSize (F:=F)*deficit K (.node μ child)/u (F:=F) K m := by
  apply (le_div_iff₀ (u_pos hK hU)).2
  rw [mul_comm (tv μ _),slack_node K μ child hv.2.1]
  have h := local_tv hK μ child hv hr hU
  have hn : 0 ≤ ∑ r, μ r*deficit K (child r) := Finset.sum_nonneg (fun r _ => child_deficit_mass hK μ child hv hr r)
  have hc := mul_le_mul_of_nonneg_right (c_one (F:=F)) hn
  change _  ≤  cSize (F:=F)*(excess K μ child+∑ r, μ r*deficit K (child r))
  linarith

theorem tv_zero_eq {A : Type*} [Fintype A] (p q : A → ℝ)
    (h : (∑ r,p r)=(∑ r,q r)) (hz : tv p q=0) : p=q := by
  have ha : (∑ r, |p r-q r|)=0 := by
    rw [tv_half_abs p q h] at hz
    linarith
  funext r
  have hle := Finset.single_le_sum (fun j (_ : j∈(Finset.univ : Finset A)) => abs_nonneg (p j-q j))
    (Finset.mem_univ r)
  rw [ha] at hle
  have he : |p r-q r|=0 := le_antisymm hle (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp he)

theorem local_unique {K : ℝ} (hK : 0 ≤ K) {m : ℕ}
    (μ : F → ℝ) (child : F → Tree F m)
    (hv : Valid (.node μ child)) (hr : RigidAt K (.node μ child))
    (hU : K ≤ u (F:=F) K m) (hz : deficit K (.node μ child)=0) : μ=star K m := by
  apply tv_zero_eq _ _ (hv.2.1.trans (star_sum (u_pos hK hU)).symm)
  have h := local_tv_deficit hK μ child hv hr hU
  rw [hz,mul_zero,zero_div] at h
  exact le_antisymm h (tv_nonneg _ _)

/-- Recursive finite transcript sum of positive mass differences. At
equal unit entering masses this is ordinary total variation. -/
def dist : {m : ℕ} → Tree F m → Tree F m → ℝ → ℝ → ℝ
  | _, .leaf, .leaf, p, q => max (p-q) 0
  | _, .node μ a, .node ν b, p,q => ∑ r, dist (a r) (b r) (p*μ r) (q*ν r)

theorem dist_triangle {m : ℕ} (a b c : Tree F m) (p q r : ℝ) :
    dist a c p r ≤ dist a b p q+dist b c q r := by
  induction a generalizing p q r with
  | leaf =>
    cases b
    cases c
    change max (p-r) 0 ≤ max (p-q) 0+max (q-r) 0
    exact max_le (by linarith [le_max_left (p-q) (0:ℝ),le_max_left (q-r) (0:ℝ)])
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  | node μ child ih =>
    cases b with
    | node ν b =>
      cases c with
      | node ξ c =>
        simp only [dist,← Finset.sum_add_distrib]
        exact Finset.sum_le_sum (fun i _ => ih i (b i) (c i) _ _ _)

theorem scale_max (k z : ℝ) (hk : 0 ≤ k) : max (k*z) 0=k*max z 0 := by
  by_cases hz : 0 ≤ z
  · rw [max_eq_left (mul_nonneg hk hz),max_eq_left hz]
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hk (le_of_not_ge hz)),max_eq_right (le_of_not_ge hz),mul_zero]

theorem dist_scale {m : ℕ} (a b : Tree F m) (p q k : ℝ) (hk : 0 ≤ k) :
    dist a b (k*p) (k*q)=k*dist a b p q := by
  induction a generalizing p q with
  | leaf =>
    cases b
    change max (k*p-k*q) 0=k*max (p-q) 0
    rw [← mul_sub,scale_max _ _ hk]
  | node μ child ih =>
    cases b with
    | node ν b =>
      simp only [dist,mul_assoc,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun r _ => ih r (b r) _ _)

theorem dist_same {m : ℕ} (t : Tree F m) (hv : Valid t) (p q : ℝ) :
    dist t t p q=max (p-q) 0 := by
  induction t generalizing p q with
  | leaf => rfl
  | node μ child ih =>
    simp only [dist]
    calc
      _ = ∑ r, μ r*max (p-q) 0 := by
        apply Finset.sum_congr rfl
        intro r _
        rw [ih r (hv.2.2 r),← sub_mul,mul_comm (p-q),scale_max _ _ (hv.1 r)]
      _ = _ := by rw [← Finset.sum_mul,hv.2.1,one_mul]

theorem dist_hybrid {m : ℕ} (μ ν : F → ℝ) (a b : F → Tree F m)
    (hμ : ∀ r, 0 ≤ μ r) (hb : ∀ r, Valid (b r)) :
    dist (.node μ a) (.node ν b) 1 1  ≤ 
      tv μ ν+∑ r, μ r*dist (a r) (b r) 1 1 := by
  simp only [dist,one_mul,tv,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  have h := dist_triangle (a r) (b r) (b r) (μ r) (μ r) (ν r)
  rw [dist_same (b r) (hb r)] at h
  have hs := dist_scale (a r) (b r) 1 1 (μ r) (hμ r)
  simp only [mul_one] at hs
  rw [hs] at h
  simpa [add_comm] using h

/-- Total accumulated excess, weighted by actual reached histories. -/
def budget (K : ℝ) : {m : ℕ} → Tree F m → ℝ
  | _, .leaf => 0
  | _, .node μ child => excess K μ child+∑ r, μ r*budget K (child r)

theorem budget_exact (K : ℝ) {m : ℕ} (t : Tree F m) (hv : Valid t) :
    budget K t=deficit K t := by
  induction t with
  | leaf => simp [budget,deficit,score]
  | node μ child ih =>
    simp only [budget]
    rw [slack_node K μ child hv.2.1]
    unfold excess
    congr 1
    exact Finset.sum_congr rfl (fun r _ => by rw [ih r (hv.2.2 r)])

/-- Depth-dependent coefficient recursion, before taking its explicit
closed form. It accounts for transporting child slack once per ancestor. -/
def coeff (K : ℝ) : ℕ → ℝ
  | 0 => 0
  | m+1 => max (cSize (F:=F)/u (F:=F) K m) (coeff K m+1/u (F:=F) K m)

theorem global_tv {K : ℝ} (hK : 0 ≤ K) {m : ℕ}
    (t : Tree F m) (hv : Valid t) (hr : RigidAt K t)
    (h : ∀ j < m, K ≤ u (F:=F) K j) :
    dist t (canonical K m) 1 1 ≤ coeff (F:=F) K m*deficit K t := by
  induction t with
  | leaf => simp [dist,canonical,coeff]
  | @node m μ child ih =>
    have hU := h m (Nat.lt_succ_self m)
    have hp := u_pos hK hU
    have hprev : ∀ j < m, K ≤ u (F:=F) K j := fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self m))
    obtain ⟨hc,_,_⟩ := canonical_exact hK m hprev
    let C := coeff (F:=F) K m
    let E := excess K μ child
    let S := ∑ r, μ r*deficit K (child r)
    let U := u (F:=F) K m
    have hE : 0 ≤ E := excess_nonneg K μ child hr
    have hS : 0 ≤ S := Finset.sum_nonneg (fun r _ => child_deficit_mass hK μ child hv hr r)
    have ht : tv μ (star K m) ≤ (cSize (F:=F)*E+S)/U := by
      apply (le_div_iff₀ hp).2
      rw [mul_comm]
      exact local_tv hK μ child hv hr hU
    have hsum : (∑ r, μ r*dist (child r) (canonical K m) 1 1) ≤ C*S := by
      unfold S
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro r _
      by_cases hpos : 0<μ r
      · rw [mul_left_comm C]
        exact mul_le_mul_of_nonneg_left (ih r (hv.2.2 r) (hr.2 r hpos) hprev) (hv.1 r)
      · have hz : μ r=0 := le_antisymm (le_of_not_gt hpos) (hv.1 r)
        simp [hz]
    change dist (.node μ child) (.node (star K m) (fun _ => canonical K m)) 1 1 ≤ _
    calc
      _  ≤  tv μ (star K m)+∑ r, μ r*dist (child r) (canonical K m) 1 1 :=
        dist_hybrid μ _ child _ hv.1 (fun _ => hc)
      _  ≤  (cSize (F:=F)*E+S)/U+C*S := add_le_add ht hsum
      _ = (cSize (F:=F)/U)*E+(C+1/U)*S := by ring
      _  ≤  max (cSize (F:=F)/U) (C+1/U)*(E+S) := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hE)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hS)
      _ = _ := by rw [slack_node K μ child hv.2.1]; rfl

/-- Closed form of the depth-sensitive coefficient. -/
theorem coeff_closed {K : ℝ} (hK : 0 ≤ K) (m : ℕ)
    (h : ∀ j < m+1, K ≤ u (F:=F) K j) :
    coeff (F:=F) K (m+1)=cSize (F:=F)+∑ j ∈ Finset.range m, 1/u (F:=F) K (j+1) := by
  induction m with
  | zero =>
    simp [coeff,u,max_eq_left (c_one (F:=F))]
  | succ m ih =>
    have hprev : ∀ j < m+1, K ≤ u (F:=F) K j :=
      fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self _))
    have h0 := hprev m (Nat.lt_succ_self m)
    have h1 := h (m+1) (Nat.lt_succ_self _)
    have hp0 := u_pos hK h0
    have hp1 := u_pos hK h1
    have hc : (cSize (F:=F)-1)*u (F:=F) K m ≤
        cSize (F:=F)*u (F:=F) K (m+1) := by
      rw [u_step]
      have he : cSize (F:=F)*(K/cSize (F:=F))=K := by field_simp [cSize_pos.ne']
      rw [mul_sub,he]
      linarith
    have hd := (div_le_div_iff₀ hp1 hp0).2 hc
    rw [sub_div] at hd
    have hmax : cSize (F:=F)/u (F:=F) K (m+1) ≤
        coeff (F:=F) K (m+1)+1/u (F:=F) K (m+1) := by
      have hh : cSize (F:=F)/u (F:=F) K m ≤ coeff (F:=F) K (m+1) :=
        le_max_left _ _
      linarith
    change max (cSize (F:=F)/u (F:=F) K (m+1))
      (coeff (F:=F) K (m+1)+1/u (F:=F) K (m+1)) = _
    rw [max_eq_right hmax,ih hprev,Finset.sum_range_succ]
    ring

/-- At the maximum feasible rigidity all reached child deficits vanish,
and the root midpoint has zero mass. -/
theorem endpoint_node {K : ℝ} (hK : 0 < K) {m : ℕ}
    (μ : F → ℝ) (child : F → Tree F m)
    (hv : Valid (.node μ child)) (hr : RigidAt K (.node μ child))
    (hU : u (F:=F) K m=K) :
    μ 0=0 ∧ (∀ r, 0 < μ r → deficit K (child r)=0) ∧
      deficit K (.node μ child)=excess K μ child := by
  have hm := scaled_midpoint hK.le μ child hv hr
  rw [hU,sub_self] at hm
  have hzero : μ 0=0 := by
    have hz : μ 0 ≤ 0 := by
      by_contra! hh
      exact (not_lt_of_ge hm) (mul_pos hh hK)
    exact le_antisymm hz (hv.1 0)
  have hsum : (∑ r, μ r*score (child r))+(∑ r, μ r*deficit K (child r))=K := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ r, μ r*u (F:=F) K m := by
        apply Finset.sum_congr rfl
        intro r _
        unfold deficit u
        ring
      _ = K := by rw [← Finset.sum_mul,hv.2.1,one_mul,hU]
  have hfirst : firstCost μ child=∑ r, μ r*score (child r) := by
    have he : firstCost μ child+μ 0*score (child 0)=∑ r, μ r*score (child r) :=
      Finset.sum_erase_add _ _ (Finset.mem_univ _)
    simpa [hzero] using he
  have hn := child_deficit_mass hK.le μ child hv hr
  have hnon : 0 ≤ ∑ r, μ r*deficit K (child r) :=
    Finset.sum_nonneg (fun r _ => hn r)
  have hc := hr.1
  rw [hfirst] at hc
  have hz : (∑ r, μ r*deficit K (child r))=0 := by linarith
  refine ⟨hzero,?_,?_⟩
  · intro r hp
    have hh : μ r*deficit K (child r) ≤ ∑ s, μ s*deficit K (child s) :=
      Finset.single_le_sum (fun s _ => hn s) (Finset.mem_univ r)
    rw [hz] at hh
    have hprod : μ r*deficit K (child r)=0 := le_antisymm hh (hn r)
    exact (mul_eq_zero.mp hprod).resolve_left hp.ne'
  · rw [slack_node K μ child hv.2.1,hz,add_zero]
    rfl

/-- Finite uniform-distribution stability on the non-midpoint set:
at least one coordinate has no positive excess. -/
theorem endpoint_local {K : ℝ} (hK : 0 < K) {m : ℕ}
    (μ : F → ℝ) (child : F → Tree F m)
    (hv : Valid (.node μ child)) (hr : RigidAt K (.node μ child))
    (hU : u (F:=F) K m=K) :
    K*tv μ (star K m) ≤ (cSize (F:=F)-1)*deficit K (.node μ child) := by
  obtain ⟨hzero,hchild,hD⟩ := endpoint_node hK μ child hv hr hU
  let S := Finset.univ.erase (0:F)
  let a := 1/cSize (F:=F)
  let e := excess K μ child
  have hsum : (∑ r ∈ S, μ r)=1 := by
    have he : (∑ r ∈ S, μ r)+μ 0=∑ r, μ r :=
      Finset.sum_erase_add _ _ (Finset.mem_univ _)
    rw [hzero,add_zero,hv.2.1] at he
    exact he
  have ha : (∑ _r ∈ S, a)=1 := by
    change (∑ _r ∈ S, 1/cSize (F:=F))=1
    simp only [Finset.sum_const,nsmul_eq_mul]
    change cSize (F:=F)*(1/cSize (F:=F))=1
    field_simp [cSize_pos.ne']
  have hex : ∃ r ∈ S, μ r ≤ a := by
    by_contra! h
    have hlt : (∑ _r ∈ S, a) < ∑ r ∈ S, μ r :=
      Finset.sum_lt_sum (fun r hr => (h r hr).le)
        ⟨1,by simp [S,one_ne_zero],h 1 (by simp [S,one_ne_zero])⟩
    rw [ha,hsum] at hlt
    exact (lt_irrefl _ hlt)
  obtain ⟨r0,hr0,hr0le⟩ := hex
  have hstar : ∀ r : F, r ≠ 0 → star K m r=a := by
    intro r hne
    rw [star,if_neg hne,hU]
    dsimp [a]
    field_simp [hK.ne',cSize_pos.ne']
  have hmid : star K m (0:F)=0 := by simp [star,hU,hK.ne']
  have hn : 0 ≤ e := excess_nonneg K μ child hr
  have hweight : ∀ r : F, μ r*score (child r)=μ r*K := by
    intro r
    by_cases hp : 0 < μ r
    · have hd := hchild r hp
      change u (F:=F) K m-score (child r)=0 at hd
      rw [hU] at hd
      rw [← sub_eq_zero.mp hd]
    · have hz : μ r=0 := le_antisymm (le_of_not_gt hp) (hv.1 r)
      simp [hz]
  have hpoint : ∀ r ∈ S, K*max (μ r-a) 0 ≤ e := by
    intro r hmem
    by_cases hh : μ r ≤ a
    · rw [max_eq_right (sub_nonpos.mpr hh),mul_zero]
      exact hn
    · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge hh))]
      have hw := weight_le_peak (fun r => μ r*score (child r)) r (Finset.mem_erase.mp hmem).1
      rw [hweight r] at hw
      unfold e excess a
      rw [mul_sub,mul_one_div]
      linarith [hw]
  have htv : tv μ (star K m)=∑ r ∈ S, max (μ r-a) 0 := by
    unfold tv
    calc
      _ = (∑ r ∈ S, max (μ r-star K m r) 0)+max (μ (0:F)-star K m (0:F)) 0 :=
        (Finset.sum_erase_add _ _ (Finset.mem_univ (0:F))).symm
      _ = ∑ r ∈ S, max (μ r-star K m r) 0 := by rw [hzero,hmid,sub_self,max_self,add_zero]
      _ = _ := Finset.sum_congr rfl (fun r hr => by rw [hstar r (Finset.mem_erase.mp hr).1])
  have hrz : max (μ r0-a) (0:ℝ)=0 := max_eq_right (sub_nonpos.mpr hr0le)
  have he : (∑ r ∈ S, max (μ r-a) 0)=∑ r ∈ S.erase r0, max (μ r-a) 0 := by
    have h := Finset.sum_erase_add S (fun r => max (μ r-a) 0) hr0
    rw [hrz,add_zero] at h
    exact h.symm
  rw [htv,he,Finset.mul_sum,hD]
  calc
    _ ≤ ∑ _r ∈ S.erase r0, e :=
      Finset.sum_le_sum (fun r hr => hpoint r (Finset.mem_erase.mp hr).2)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem hr0]
      have hp : 1 ≤ S.card := Nat.one_le_of_lt (Finset.card_pos.mpr ⟨r0,hr0⟩)
      rw [Nat.cast_sub hp,Nat.cast_one]
      rfl

/-- Sharp endpoint upper bound on the actual finite transcript distance.
Equality witnesses are proved in the manuscript and independently tested. -/
theorem endpoint_global {K : ℝ} (hK : 0 < K) {m : ℕ}
    (μ : F → ℝ) (child : F → Tree F m)
    (hv : Valid (.node μ child)) (hr : RigidAt K (.node μ child))
    (hU : u (F:=F) K m=K)
    (h : ∀ j < m, K ≤ u (F:=F) K j) :
    dist (.node μ child) (canonical K (m+1)) 1 1 ≤
      (cSize (F:=F)-1)*deficit K (.node μ child)/K := by
  obtain ⟨_,hchild,_⟩ := endpoint_node hK μ child hv hr hU
  obtain ⟨hc,_,_⟩ := canonical_exact hK.le m h
  have hs : (∑ r, μ r*dist (child r) (canonical K m) 1 1) ≤ 0 := by
    calc
      _ ≤ ∑ _r : F, (0:ℝ) := by
        apply Finset.sum_le_sum
        intro r _
        by_cases hp : 0 < μ r
        · have hh := global_tv hK.le (child r) (hv.2.2 r) (hr.2 r hp) h
          rw [hchild r hp,mul_zero] at hh
          exact mul_nonpos_of_nonneg_of_nonpos (hv.1 r) hh
        · have hz : μ r=0 := le_antisymm (le_of_not_gt hp) (hv.1 r)
          simp [hz]
      _ = 0 := by simp
  have hl := endpoint_local hK μ child hv hr hU
  have ht : tv μ (star K m) ≤ (cSize (F:=F)-1)*deficit K (.node μ child)/K := by
    apply (le_div_iff₀ hK).2
    simpa [mul_comm] using hl
  change dist (.node μ child) (.node (star K m) (fun _ => canonical K m)) 1 1 ≤ _
  have hb := dist_hybrid μ (star K m) child (fun _ => canonical K m) hv.1 (fun _ => hc)
  linarith

end
end RiemannR247

#print axioms RiemannR247.canonical_exact
#print axioms RiemannR247.feasible_all
#print axioms RiemannR247.canonical_actual
#print axioms RiemannR247.tv_half_abs
#print axioms RiemannR247.excess_nonneg
#print axioms RiemannR247.scaled_midpoint
#print axioms RiemannR247.local_tv
#print axioms RiemannR247.local_tv_deficit
#print axioms RiemannR247.local_unique
#print axioms RiemannR247.dist_triangle
#print axioms RiemannR247.dist_scale
#print axioms RiemannR247.dist_same
#print axioms RiemannR247.dist_hybrid
#print axioms RiemannR247.budget_exact
#print axioms RiemannR247.global_tv

#print axioms RiemannR247.coeff_closed
#print axioms RiemannR247.endpoint_node
#print axioms RiemannR247.endpoint_local
#print axioms RiemannR247.endpoint_global
