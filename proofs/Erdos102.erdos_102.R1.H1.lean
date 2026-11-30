import OMAReductions.R_Erdos102_erdos_102_R1
import Mathlib

/-! The auxiliary quantifier includes c = 0, unlike the parent problem.
Arbitrarily many points on a parabola have at most two on any line.
This refutes only the auxiliary hypothesis, not Erdős Problem 102. -/
open Erdos102 EuclideanGeometry Filter
open scoped Classical

private def parabola (i : ℕ) : ℝ² :=
  EuclideanSpace.single (0 : Fin 2) (i : ℝ) +
    EuclideanSpace.single (1 : Fin 2) ((i : ℝ)^2)

private lemma parabola_injective : Function.Injective parabola := by
  intro i j h
  have e := congrArg (fun x : ℝ² => x 0) h
  have e' : (i : ℝ) = (j : ℝ) := by
    simpa [parabola, EuclideanSpace.single_apply] using e
  exact_mod_cast e'

private lemma parabola_no_three (L : AffineSubspace ℝ ℝ²) (hL : IsLine L)
    (a b c : ℕ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : parabola a ∈ L) (hb : parabola b ∈ L) (hc : parabola c ∈ L) :
    False := by
  have hrank : Module.finrank ℝ L.direction = 1 := hL
  let u : L.direction := ⟨parabola b -ᵥ parabola a,
    AffineSubspace.vsub_mem_direction hb ha⟩
  let v : L.direction := ⟨parabola c -ᵥ parabola a,
    AffineSubspace.vsub_mem_direction hc ha⟩
  have hu : u ≠ 0 := by
    intro he
    have e := congrArg (fun x : L.direction => (x : ℝ²) 0) he
    have e' : (b : ℝ) - (a : ℝ) = 0 := by
      simpa [u, parabola, vsub_eq_sub, EuclideanSpace.single_apply] using e
    exact hab (by exact_mod_cast (sub_eq_zero.mp e').symm)
  obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_nonzero' u hu).mp hrank v
  have e0 := congrArg (fun x : L.direction => (x : ℝ²) 0) hs
  have e1 := congrArg (fun x : L.direction => (x : ℝ²) 1) hs
  have e0' : s * ((b : ℝ) - (a : ℝ)) = (c : ℝ) - (a : ℝ) := by
    simpa [u, v, parabola, vsub_eq_sub, EuclideanSpace.single_apply, smul_eq_mul] using e0
  have e1' : s * ((b : ℝ)^2 - (a : ℝ)^2) = (c : ℝ)^2 - (a : ℝ)^2 := by
    simpa [u, v, parabola, vsub_eq_sub, EuclideanSpace.single_apply, smul_eq_mul] using e1
  have hp : ((c : ℝ) - (a : ℝ)) * ((c : ℝ) - (b : ℝ)) = 0 := by
    calc
      _ = ((c : ℝ)^2 - (a : ℝ)^2) -
          ((a : ℝ) + (b : ℝ)) * ((c : ℝ) - (a : ℝ)) := by ring
      _ = 0 := by rw [← e1', ← e0']; ring
  rcases mul_eq_zero.mp hp with he | he
  · exact hac (by exact_mod_cast (sub_eq_zero.mp he).symm)
  · exact hbc (by exact_mod_cast (sub_eq_zero.mp he).symm)

theorem OMA.disproof : ¬ OMA.R_Erdos102_erdos_102_R1.H1 := by
  classical
  intro h
  unfold OMA.R_Erdos102_erdos_102_R1.H1 at h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (h 0 3)
  let P := (Finset.range N).image parabola
  have hcard : P.card = N := by
    simp [P, Finset.card_image_of_injective _ parabola_injective]
  obtain ⟨L, hL, h3⟩ := hN N le_rfl P hcard (by positivity)
  unfold Erdos102.pointsOn at h3
  obtain ⟨S, hS, hS3⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hS3
  have get (x : ℝ²) (hx : x ∈ ({a,b,c} : Finset ℝ²)) :
      ∃ i : ℕ, parabola i = x ∧ parabola i ∈ L := by
    obtain ⟨hxP, hxL⟩ := Finset.mem_filter.mp (hS hx)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxP
    exact ⟨i, rfl, hxL⟩
  obtain ⟨i, hi, hiL⟩ := get a (by simp)
  obtain ⟨j, hj, hjL⟩ := get b (by simp)
  obtain ⟨k, hk, hkL⟩ := get c (by simp)
  exact parabola_no_three L hL i j k
    (fun e => hab (hi.symm.trans ((congrArg parabola e).trans hj)))
    (fun e => hac (hi.symm.trans ((congrArg parabola e).trans hk)))
    (fun e => hbc (hj.symm.trans ((congrArg parabola e).trans hk))) hiL hjL hkL
