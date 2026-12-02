import R243

/-! Actual multilinear coefficient trees, Boolean suffix summation, and
two-way translation of ordinary coefficient messages to the affine error game. -/
namespace RiemannR248
open Finset RiemannR243
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
universe u
variable {F : Type u} [Field F]

@[reducible] def Input (F : Type u) : ℕ → Type u
  | 0 => PUnit
  | m+1 => F × Input F m

/-- Coefficients in the first variable: a + X*b, with both children
multilinear in the remaining variables. This represents all multilinear
polynomials, including arbitrary coefficients and the zero polynomial. -/
inductive Poly (F : Type*) : ℕ → Type _
  | const : F → Poly F 0
  | node {m : ℕ} : Poly F m → Poly F m → Poly F (m+1)

def eval : {m : ℕ} → Poly F m → Input F m → F
  | _, .const a, _ => a
  | _, .node a b, x => eval a x.2 + x.1*eval b x.2

def add : {m : ℕ} → Poly F m → Poly F m → Poly F m
  | _, .const a, .const b => .const (a+b)
  | _, .node a b, .node c d => .node (add a c) (add b d)

def scale (k : F) : {m : ℕ} → Poly F m → Poly F m
  | _, .const a => .const (k*a)
  | _, .node a b => .node (scale k a) (scale k b)

def specialize {m : ℕ} (p : Poly F (m+1)) (x : F) : Poly F m :=
  match p with
  | .node a b => add a (scale x b)

theorem eval_add {m : ℕ} (p q : Poly F m) (x : Input F m) :
    eval (add p q) x = eval p x + eval q x := by
  induction p with
  | const a => cases q; rfl
  | node a b ha hb =>
    cases q with
    | node c d =>
      simp only [add,eval,ha,hb]
      ring

theorem eval_scale (k : F) {m : ℕ} (p : Poly F m) (x : Input F m) :
    eval (scale k p) x = k*eval p x := by
  induction p with
  | const a => rfl
  | node a b ha hb =>
    simp only [scale,eval,ha,hb]
    ring

theorem specialize_eval {m : ℕ} (p : Poly F (m+1)) (r : F) (x : Input F m) :
    eval (specialize p r) x = eval p (r,x) := by
  cases p with
  | node a b => simp [specialize,eval,eval_add,eval_scale]

/-- Direct Boolean hypercube sum: every length-m Boolean tuple is
visited once, independent of polynomial structure. -/
def cubeSum : (m : ℕ) → (Input F m → F) → F
  | 0, f => f PUnit.unit
  | m+1, f => cubeSum m (fun x => f (0,x)) + cubeSum m (fun x => f (1,x))

theorem cube_add (m : ℕ) (f g : Input F m → F) :
    cubeSum m (fun x => f x+g x)=cubeSum m f+cubeSum m g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [cubeSum,ih]; ring

theorem cube_scale (m : ℕ) (k : F) (f : Input F m → F) :
    cubeSum m (fun x => k*f x)=k*cubeSum m f := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [cubeSum,ih]; ring

def total {m : ℕ} (p : Poly F m) : F := cubeSum m (eval p)

def honestA {m : ℕ} (p : Poly F (m+1)) : F :=
  match p with | .node a _ => total a

def honestB {m : ℕ} (p : Poly F (m+1)) : F :=
  match p with | .node _ b => total b

theorem honest_eval {m : ℕ} (p : Poly F (m+1)) (r : F) :
    total (specialize p r)=ordinary (honestA p) (honestB p) r := by
  cases p with
  | node a b =>
    change cubeSum m (fun x => eval (add a (scale r b)) x) =
      cubeSum m (eval a)+cubeSum m (eval b)*r
    simp only [eval_add,eval_scale,cube_add,cube_scale]
    ring

theorem total_split {m : ℕ} (p : Poly F (m+1)) :
    total p=total (specialize p 0)+total (specialize p 1) := by
  unfold total
  change cubeSum m (fun x => eval p (0,x))+cubeSum m (fun x => eval p (1,x))=_
  have h0 : (fun x : Input F m => eval p (0,x)) = eval (specialize p 0) :=
    funext (fun x => (specialize_eval p 0 x).symm)
  have h1 : (fun x : Input F m => eval p (1,x)) = eval (specialize p 1) :=
    funext (fun x => (specialize_eval p 1 x).symm)
  rw [h0,h1]

theorem honest_endpoints {m : ℕ} (p : Poly F (m+1)) :
    ordinary (honestA p) (honestB p) 0 +
      ordinary (honestA p) (honestB p) 1=total p := by
  rw [← honest_eval,← honest_eval]
  exact (total_split p).symm

/-- Ordinary legal coefficient messages correspond bijectively to slopes.
The test is on actual endpoint sums, not an assumed error relation. -/
theorem legal_slope {m : ℕ} (h2 : (2:F) ≠ 0) (p : Poly F (m+1))
    (claim a b : F) :
    ordinary a b 0+ordinary a b 1=claim ↔
      a=honestA p+(claim-total p)/2-(b-honestB p)/2 := by
  have he := honest_endpoints p
  have hh : ordinary a b 0+ordinary a b 1=claim ↔
      ordinary (a-honestA p) (b-honestB p) 0+
        ordinary (a-honestA p) (b-honestB p) 1=claim-total p := by
    unfold ordinary at *
    constructor
    · intro h; linear_combination h - he
    · intro h; linear_combination h + he
  rw [hh,endpoint_normalization h2]
  constructor <;> intro h <;> linear_combination h

theorem legal_transition {m : ℕ} (h2 : (2:F) ≠ 0) (p : Poly F (m+1))
    (claim a b : F) (h : ordinary a b 0+ordinary a b 1=claim) (r : F) :
    ordinary a b (r+1/2)-total (specialize p (r+1/2)) =
      step (claim-total p) (b-honestB p) r := by
  rw [honest_eval,(legal_slope h2 p claim a b).1 h]
  unfold ordinary step
  ring

theorem legal_honesty {m : ℕ} (h2 : (2:F) ≠ 0) (p : Poly F (m+1))
    (claim a b : F) (h : ordinary a b 0+ordinary a b 1=claim) :
    (a=honestA p ∧ b=honestB p) ↔ (claim-total p=0 ∧ b-honestB p=0) := by
  constructor
  · rintro ⟨rfl,rfl⟩
    rw [honest_endpoints] at h
    simp [h]
  · rintro ⟨hc,hb⟩
    have hbe := sub_eq_zero.mp hb
    refine ⟨?_,hbe⟩
    rw [(legal_slope h2 p claim a b).1 h,hc,hb]
    simp

variable [Fintype F] [DecidableEq F]

/-- Received ordinary affine coefficients (a,b), or a malformed message
represented by abort. Endpoint-inconsistent coefficients are rejected
by the actual verifier, not by a promise on strategies. -/
inductive Messages (F : Type*) : ℕ → Type _
  | leaf : Messages F 0
  | abort {m : ℕ} : Messages F (m+1)
  | send {m : ℕ} (a b : F) (next : F → Messages F m) : Messages F (m+1)

def actualRisk : {m : ℕ} → Tree F m → Poly F m → Messages F m → F → ℝ
  | _, .leaf, .const v, .leaf, claim => if claim=v then 0 else 1
  | _, .node _ _, _, .abort, _ => 1
  | _, .node μ child, p, .send a b next, claim =>
    if ordinary a b 0+ordinary a b 1=claim then
      ∑ r, μ r*actualRisk (child r) (specialize p (r+1/2)) (next r) (ordinary a b (r+1/2))
    else 1

def actualDeviation : {m : ℕ} → Tree F m → Poly F m → Messages F m → F → ℝ
  | _, .leaf, _, .leaf, _ => 0
  | _, .node _ _, _, .abort, _ => 1
  | _, .node μ child, p, .send a b next, claim =>
    if ordinary a b 0+ordinary a b 1=claim ∧ a=honestA p ∧ b=honestB p then
      ∑ r, μ r*actualDeviation (child r) (specialize p (r+1/2)) (next r) (ordinary a b (r+1/2))
    else 1

def decode : {m : ℕ} → Poly F m → Messages F m → F → Plan F m
  | _, _, .leaf, _ => .leaf
  | _, _, .abort, _ => .abort
  | _, p, .send a b next, claim =>
    if ordinary a b 0+ordinary a b 1=claim then
      .send (b-honestB p) (fun r => decode (specialize p (r+1/2)) (next r) (ordinary a b (r+1/2)))
    else .abort

def encode : {m : ℕ} → Poly F m → Plan F m → F → Messages F m
  | _, _, .leaf, _ => .leaf
  | _, _, .abort, _ => .abort
  | _, p, .send b next, claim =>
    let a' := honestA p+(claim-total p)/2-b/2
    let b' := honestB p+b
    .send a' b' (fun r => encode (specialize p (r+1/2)) (next r) (ordinary a' b' (r+1/2)))

theorem risk_translation (h2 : (2:F) ≠ 0) {m : ℕ}
    (t : Tree F m) (p : Poly F m) (s : Messages F m) (claim : F) :
    actualRisk t p s claim=risk t (decode p s claim) (claim-total p) := by
  induction t generalizing claim with
  | leaf =>
    cases p with
    | const v =>
      cases s
      simp [actualRisk,decode,risk,total,cubeSum,eval,sub_eq_zero]
  | node μ child ih =>
    cases s with
    | abort => rfl
    | send a b next =>
      by_cases h : ordinary a b 0+ordinary a b 1=claim
      · simp only [actualRisk,decode,if_pos h,risk]
        apply Finset.sum_congr rfl
        intro r _
        rw [ih r,legal_transition h2 p claim a b h r]
      · simp [actualRisk,decode,h,risk]

theorem deviation_translation (h2 : (2:F) ≠ 0) {m : ℕ}
    (t : Tree F m) (p : Poly F m) (s : Messages F m) (claim : F) :
    actualDeviation t p s claim=deviation t (decode p s claim) (claim-total p) := by
  induction t generalizing claim with
  | leaf => cases s; rfl
  | node μ child ih =>
    cases s with
    | abort => rfl
    | send a b next =>
      by_cases h : ordinary a b 0+ordinary a b 1=claim
      · by_cases hh : a=honestA p ∧ b=honestB p
        · have he := (legal_honesty h2 p claim a b h).1 hh
          simp only [actualDeviation,decode,if_pos h,if_pos (And.intro h hh),deviation,if_pos he]
          apply Finset.sum_congr rfl
          intro r _
          rw [ih r,legal_transition h2 p claim a b h r]
        · have he : ¬ (claim-total p=0 ∧ b-honestB p=0) :=
            fun hx => hh ((legal_honesty h2 p claim a b h).2 hx)
          have hh' : ¬ (ordinary a b 0+ordinary a b 1=claim ∧ a=honestA p ∧ b=honestB p) :=
            fun hx => hh hx.2
          simp only [actualDeviation,decode,if_pos h,if_neg hh',deviation,if_neg he]
      · simp [actualDeviation,decode,h,deviation]

/-- Every error plan is realized by ordinary messages for every
multilinear polynomial and entering claim. -/
theorem decode_encode (h2 : (2:F) ≠ 0) {m : ℕ}
    (p : Poly F m) (s : Plan F m) (claim : F) :
    decode p (encode p s claim) claim=s := by
  induction s generalizing claim with
  | leaf => rfl
  | abort => rfl
  | send b next ih =>
    let a' := honestA p+(claim-total p)/2-b/2
    let b' := honestB p+b
    have he : b'-honestB p=b := by dsimp [b']; ring
    have h : ordinary a' b' 0+ordinary a' b' 1=claim := by
      apply (legal_slope h2 p claim a' b').2
      rw [he]
    change (if ordinary a' b' 0+ordinary a' b' 1=claim then
      Plan.send (b'-honestB p) (fun r => decode (specialize p (r+1/2))
        (encode (specialize p (r+1/2)) (next r) (ordinary a' b' (r+1/2)))
        (ordinary a' b' (r+1/2))) else Plan.abort)=_
    rw [if_pos h,he]
    congr 1
    funext r
    exact ih r _ _

/-- Exact optimum for actual polynomial verifier, not a surrogate game. -/
theorem actual_exact (h2 : (2:F) ≠ 0) {m : ℕ} (t : Tree F m) (ht : Valid t)
    (p : Poly F m) (claim : F) (hc : claim ≠ total p) :
    (∀ s : Messages F m, score t ≤ actualRisk t p s claim) ∧
    ∃ s : Messages F m, actualRisk t p s claim=score t := by
  obtain ⟨hl,⟨s,hs⟩⟩ := exact_rejection h2 t ht (claim-total p) (sub_ne_zero.mpr hc)
  refine ⟨fun a => ?_,encode p s claim,?_⟩
  · rw [risk_translation h2]; exact hl _
  · rw [risk_translation h2,decode_encode h2,hs]

theorem actual_rigidity (h2 : (2:F) ≠ 0) {K : ℝ} (hK : K ≤ 1) {m : ℕ}
    (t : Tree F m) (ht : Valid t) (p : Poly F m) :
    (∀ s : Messages F m, K*actualDeviation t p s (total p) ≤ actualRisk t p s (total p)) ↔ RigidAt K t := by
  rw [← rigidity_iff h2 hK t ht]
  constructor
  · intro h s
    have hh := h (encode p s (total p))
    rw [deviation_translation h2,risk_translation h2,decode_encode h2,sub_self] at hh
    exact hh
  · intro h s
    rw [deviation_translation h2,risk_translation h2,sub_self]
    exact h _

end
end RiemannR248

#print axioms RiemannR248.eval_add
#print axioms RiemannR248.eval_scale
#print axioms RiemannR248.specialize_eval
#print axioms RiemannR248.cube_add
#print axioms RiemannR248.cube_scale
#print axioms RiemannR248.honest_eval
#print axioms RiemannR248.total_split
#print axioms RiemannR248.honest_endpoints
#print axioms RiemannR248.legal_slope
#print axioms RiemannR248.legal_transition
#print axioms RiemannR248.legal_honesty
#print axioms RiemannR248.risk_translation
#print axioms RiemannR248.deviation_translation
#print axioms RiemannR248.decode_encode
#print axioms RiemannR248.actual_exact
#print axioms RiemannR248.actual_rigidity
