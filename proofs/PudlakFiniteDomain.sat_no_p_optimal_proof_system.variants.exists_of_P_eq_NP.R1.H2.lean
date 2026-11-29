import OMAReductions.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_variants_exists_of_P_eq_NP_R1

-- Original solver: @steveDOTdigital
-- Shorter candidate: misothy, assisted by ChatGPT GPT-6.2.
open ComplexityTheory PudlakFiniteDomain

theorem OMA.solution : OMA.R_PudlakFiniteDomain_sat_no_p_optimal_proof_system_variants_exists_of_P_eq_NP_R1.H2 := by
  intro L r time sound fixed
  exact ⟨⟨time, fun y => ⟨fun h => ⟨y, fixed _ h⟩, fun ⟨w,h⟩ => h ▸ sound w⟩⟩,
    fun Q hQ => ⟨Q,hQ.1,fun w => fixed _ ((hQ.2 _).2 ⟨w,rfl⟩)⟩⟩
