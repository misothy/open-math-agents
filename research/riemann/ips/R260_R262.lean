import Mathlib
open scoped BigOperators
namespace RiemannR260R262

section Ring
variable {R : Type*} [CommRing R]

def geom (e : R) : ℕ → R
  | 0 => 0
  | n+1 => geom e n + e^n

theorem geom_telescopes (e : R) (n : ℕ) :
    (1-e)*geom e n = 1-e^n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    calc
      (1-e)*geom e (n+1) = (1-e)*geom e n + (1-e)*e^n := by simp [geom, mul_add]
      _ = 1-e^n + (1-e)*e^n := by rw [ih]
      _ = 1-e^(n+1) := by rw [pow_succ]; ring

theorem frob_leaf (x : R) (n : ℕ) :
    (x^2-x)*geom x n = x^(n+1)-x := by
  calc
    (x^2-x)*geom x n = -(x*((1-x)*geom x n)) := by ring
    _ = x^(n+1)-x := by rw [geom_telescopes, pow_succ]; ring

theorem frob_product (a b : R) (q : ℕ) :
    (a*b)^q-a*b = b^q*(a^q-a)+a*(b^q-b) := by
  rw [mul_pow]
  ring

theorem indicator_leaf (f j : R) (n : ℕ) :
    (j*(1-f^n))*f = -(f^(n+1)-f)*j := by rw [pow_succ]; ring

theorem weighted_product (j a b c d u v : R)
    (hu : u=j*(a-b)) (hv : v=j*(c-d)) :
    a*v+u*d=j*(a*c-b*d) := by rw [hu,hv]; ring

theorem weighted_add (j a b c d u v : R)
    (hu : u=j*(a-b)) (hv : v=j*(c-d)) :
    u+v=j*((a+c)-(b+d)) := by rw [hu,hv]; ring

theorem weighted_sub (j a b c d u v : R)
    (hu : u=j*(a-b)) (hv : v=j*(c-d)) :
    u-v=j*((a-c)-(b-d)) := by rw [hu,hv]; ring

def correction (d : R) (k : ℕ) : R := 1-(1-d)^k

theorem correction_zero (k : ℕ) : correction (0:R) k = 0 := by simp [correction]

theorem correction_full (d : R) (k : ℕ) (h : (1-d)^k=0) :
    correction d k=1 := by simp [correction,h]

theorem correction_factor (d p z : R) (k : ℕ)
    (h : 1-d=p*z) (hp : p^k=0) : correction d k=1 := by
  apply correction_full
  rw [h,mul_pow,hp,zero_mul]

theorem hilbert_full (d : R) (k : ℕ) (h : (1-d)^k=0) :
    d*geom (1-d) k=1 := by
  calc
    d*geom (1-d) k = (1-(1-d))*geom (1-d) k := by ring
    _ = 1 := by rw [geom_telescopes,h,sub_zero]

end Ring

section Hom
variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

theorem normalized_zero (zeroEval : A →+* B) (c base : A)
    (h : zeroEval c = zeroEval base) :
    zeroEval (c-base)=0 := by rw [map_sub,h,sub_self]

theorem quotient_lift (zeroEval fullEval : A →+* B) (red : B →+* C)
    (d : A) (k : ℕ) (hzero : zeroEval d=0) (hfull : red (fullEval d)=1)
    (hnil : ∀ b : B, red b=0 → b^k=0) :
    zeroEval (correction d k)=0 ∧ fullEval (correction d k)=1 := by
  have he : red (1-fullEval d)=0 := by rw [map_sub,map_one,hfull,sub_self]
  have hp := hnil _ he
  constructor
  · simp [correction,hzero]
  · simp [correction,hp]

theorem quotient_normalized_lift (zeroEval fullEval : A →+* B)
    (red : B →+* C) (c base : A) (k : ℕ)
    (hz : zeroEval c = zeroEval base)
    (hc : red (fullEval c)=1) (hb : red (fullEval base)=0)
    (hnil : ∀ b : B, red b=0 → b^k=0) :
    zeroEval (correction (c-base) k)=0 ∧ fullEval (correction (c-base) k)=1 := by
  apply quotient_lift zeroEval fullEval red (c-base) k (normalized_zero zeroEval c base hz)
  · rw [map_sub,map_sub,hc,hb,sub_zero]
  · exact hnil

end Hom

section Difference
variable {R : Type*} [CommRing R]

def block (h : ℕ → R) (t : ℕ) : ℕ → R
  | 0 => 1
  | n+1 => h t * block h (t+1) n
termination_by n => n

theorem block_snoc (h : ℕ → R) (t n : ℕ) :
    block h t (n+1)=block h t n*h (t+n) := by
  induction n generalizing t with
  | zero => simp [block]
  | succ n ih =>
    rw [block, ih (t+1)]
    rw [show t+1+n=t+(n+1) by omega]
    rw [show block h t (n+1)=h t*block h (t+1) n by rw [block]]
    ring

theorem block_difference (h : ℕ → R) (t n : ℕ) :
    block h (t+1) (n+1)-block h t (n+1) =
      block h (t+1) n*(h (t+(n+1))-h t) := by
  rw [block_snoc h (t+1) n]
  rw [show block h t (n+1)=h t*block h (t+1) n by rw [block]]
  rw [show t+1+n=t+(n+1) by omega]
  ring

def delta (h : ℕ → R) : ℕ → ℕ → R
  | 0,t => h t
  | d+1,t => delta h d (t+1)-delta h d t

theorem reciprocal_step (p : R) (h : ℕ → R)
    (hi : ∀ t, h t*(1-p*(t:R))=1) (t j : ℕ) :
    h (t+j)-h t = p*(j:R)*h t*h (t+j) := by
  calc
    h (t+j)-h t =
      h (t+j)*(h t*(1-p*(t:R))) - h t*(h (t+j)*(1-p*((t+j:ℕ):R))) := by rw [hi t,hi (t+j)]; ring
    _ = p*(j:R)*h t*h (t+j) := by push_cast; ring

theorem delta_closed (p : R) (h : ℕ → R)
    (hi : ∀ t, h t*(1-p*(t:R))=1) (d t : ℕ) :
    delta h d t = p^d*(d.factorial:R)*block h t (d+1) := by
  induction d generalizing t with
  | zero => simp [delta,block]
  | succ d ih =>
    rw [delta, ih (t+1), ih t]
    calc
      p^d*(d.factorial:R)*block h (t+1) (d+1) -
          p^d*(d.factorial:R)*block h t (d+1) =
        p^d*(d.factorial:R)*(block h (t+1) (d+1)-block h t (d+1)) := by ring
      _ = p^d*(d.factorial:R)*(block h (t+1) d*(p*((d+1:ℕ):R)*h t*h (t+(d+1)))) := by
        rw [block_difference,reciprocal_step p h hi t (d+1)]
      _ = p^(d+1)*((d+1).factorial:R)*block h t (d+1+1) := by
        have hb : block h t (d+1+1)=h t*(block h (t+1) d*h (t+(d+1))) := by
          rw [block,block_snoc h (t+1) d]
          rw [show t+1+d=t+(d+1) by omega]
        rw [hb,Nat.factorial_succ,Nat.cast_mul,pow_succ]
        ring

end Difference

theorem crt_coordinate {I : Type*} [Fintype I] [DecidableEq I]
    {R : Type*} [CommRing R] (v : I → I → R) (j : I) :
    (∑ i : I, if i=j then v i j else 0) = v j j := by simp

end RiemannR260R262

#print axioms RiemannR260R262.geom_telescopes
#print axioms RiemannR260R262.frob_leaf
#print axioms RiemannR260R262.frob_product
#print axioms RiemannR260R262.indicator_leaf
#print axioms RiemannR260R262.weighted_product
#print axioms RiemannR260R262.weighted_add
#print axioms RiemannR260R262.weighted_sub
#print axioms RiemannR260R262.correction_zero
#print axioms RiemannR260R262.correction_full
#print axioms RiemannR260R262.correction_factor
#print axioms RiemannR260R262.hilbert_full
#print axioms RiemannR260R262.normalized_zero
#print axioms RiemannR260R262.quotient_lift
#print axioms RiemannR260R262.quotient_normalized_lift
#print axioms RiemannR260R262.block_snoc
#print axioms RiemannR260R262.block_difference
#print axioms RiemannR260R262.reciprocal_step
#print axioms RiemannR260R262.delta_closed
#print axioms RiemannR260R262.crt_coordinate
