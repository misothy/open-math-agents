import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R4_H1_R1_H2_R1
import Mathlib

-- Attribution: the incumbent's averaging identity and @weed1231's
-- accepted sibling proof (blob 5e4b88cc163c76f83e9e41ebc75a6121a049dc2b).
-- Direct distributivity removes the intermediate equality proof.
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R4_H1_R1_H2_R1.H1 := by
  intro M F G b t
  simp_rw [sub_mul]
  rw [Finset.expect_sub_distrib, ← Finset.mul_expect]
  constructor <;> intro h <;> linarith
