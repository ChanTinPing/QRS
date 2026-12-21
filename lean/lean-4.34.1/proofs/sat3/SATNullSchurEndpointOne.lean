module

public import SATNullSchurCertificate
@[expose] public section

/-! The proper order-three node at full weight. -/

noncomputable section
namespace Response.SATSign

private def firstRow3 : SchurNullNodeRow := nullSchurNodeRows3.headD ⟨0,0,[]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
theorem nullSchurFirstRow3_checked : NullSchurNodeCheck 0 28 32 firstRow3 true := by
  schur_certificate

/-- The genuine order-three response at the first grid point is at most 0.27. -/
theorem nullSchurThreeResponse_one : nullSchurThreeResponse 1≤0.270 := by
  have hRow : firstRow3∈nullSchurNodeRows3 := by
    unfold firstRow3 nullSchurNodeRows3
    exact List.mem_cons_self
  have hY : firstRow3.yUnits<10^6 := by decide +kernel
  obtain ⟨hFit,hCheck⟩ := nullSchurFirstRow3_checked
  have h := nullSchurNode_response_of_table_check firstRow3 true (Or.inr hRow) hY hFit hCheck
  change nullSchurThreeResponse ((1:ℝ)-(0:ℕ)/10^6)≤((2700000:ℤ):ℝ)/10^7 at h
  norm_num at h ⊢
  exact h

end Response.SATSign
