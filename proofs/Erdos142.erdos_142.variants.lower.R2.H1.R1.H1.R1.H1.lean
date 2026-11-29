import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H1_R1
import Mathlib

-- The two-element subset {1,2} of [1,4] is three-AP-free by cardinality.
-- At j=1 the target would require r 3 4 <= 1.
open Erdos142

theorem OMA.disproof : ¬ OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H1_R1.H1 := by
  intro h
  have hb : 2 ≤ r 3 4 := by
    let S : Finset ℕ := {1, 2}
    have hs : S ⊆ Finset.Icc 1 4 := by decide
    have hf : (S : Set ℕ).IsAPOfLengthFree 3 := by
      intro T hT hAP
      have hh := Set.encard_le_encard hT
      have hc : T.encard = 3 := hAP.card
      rw [hc, Set.encard_coe_eq_coe_finsetCard] at hh
      norm_num [S] at hh
    change 2 ≤ sSup {Finset.card T | (T) (_ : T ⊆ Finset.Icc 1 4)
      (_ : (T : Set ℕ).IsAPOfLengthFree 3)}
    apply le_csSup
    · refine ⟨4, ?_⟩
      rintro _ ⟨T, hT, _, rfl⟩
      simpa using Finset.card_le_card hT
    · exact ⟨S, hs, hf, by decide⟩
  have hj := h 1
  norm_num at hj
  have hb' : (2 : ℝ) ≤ (r 3 4 : ℝ) := by exact_mod_cast hb
  linarith
