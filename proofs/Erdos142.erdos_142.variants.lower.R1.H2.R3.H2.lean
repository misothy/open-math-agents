import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3
import Mathlib

-- Original solver: @Raimo33
-- Candidate shorter proof by misothy, assisted by ChatGPT GPT-6.2.
-- Combine the two positive-denominator inequalities directly.

open Real Filter

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3.H2 := by
  intro A C c ε hA hC hc hε
  have l : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := ((tendsto_exp_mul_div_rpow_atTop (A / ε) c hc).comp
    ((tendsto_rpow_atTop hε).comp l)).eventually_ge_atTop C
  filter_upwards [h, l.eventually_gt_atTop 0] with N hN hL
  simp only [Function.comp] at hN
  set L := log (N : ℝ)
  rw [← Real.rpow_mul hL.le, show ε * (A / ε) = A by field_simp] at hN
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hL A)] at hN ⊢
  rw [neg_mul, Real.exp_neg]
  calc
    _ = (C * L ^ A) / exp (c * L ^ ε) := by field_simp
    _ ≤ 1 := (div_le_iff₀ (exp_pos _)).2 (by simpa using hN)
