module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldLocalReadback
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators ENNReal
noncomputable section

/-- Literal ordered old-tip clock envelope. The length fed into
the physical private calibration includes σ once, and the old
mark is paid once through the original shared-dial coefficient. -/
theorem off_short_old_actual_cell_envelope
    (N d D k a b J : ℕ) (G : Graph) (h H dial : ℝ)
    (hh : 0<h) (hH : 1≤H) (hd : D+J+1≤d) (hk : k+1+a+b≤J)
    (hDial : dial∈Icc (0:ℝ) 1) (hEnv : H^(1+2*J)≤2)
    (hCal : DegreeGatePhysicalRowCal N D G (ENNReal.ofReal dial) h H)
    (z : DegreeGateHostMarkedObject)
    (hz : z∈degreeGateNativeMarkedSector N d (k+1+a) (k+1+b) (k+1) G) :
    |degreeGateNativeMarkedCoefficient N d G 1 dial z|≤
      (4*degreeGateModelQ h 1)*degreeGateForkMass h a b (k+1) 1 := by
  let r := ENNReal.ofReal dial
  letI : Fact (r≤1) := ⟨by unfold r; simpa using ENNReal.ofReal_le_ofReal hDial.2⟩
  have hr : r.toReal=dial := ENNReal.toReal_ofReal hDial.1
  have hA : D+(k+1+a)+1≤d := by omega
  have hB : D+(k+1+b)+1≤d := by omega
  have hTerm₁ : k+1+a-(k+1)=a := by omega
  have hTerm₂ : k+1+b-(k+1)=b := by omega
  have hK := degree_gate_native_sector_coefficient_bound N d D (k+1+a) (k+1+b) (k+1)
    G 1 h H r (by norm_num) hh (by linarith) hA hB hCal z hz
  rw [hr,hTerm₁,hTerm₂] at hK
  have hp : H^(1+2*(k+1+a+b))≤2 :=
    (pow_le_pow_right₀ hH (show 1+2*(k+1+a+b)≤1+2*J by omega)).trans hEnv
  have hQ : 0≤degreeGateModelQ h 1 := by unfold degreeGateModelQ; positivity
  have hF := degree_gate_fork_mass_pos h hh a b (k+1)
  calc
    _ ≤ _ := hK
    _ ≤ 2*(2*degreeGateModelQ h 1*degreeGateForkMass h a b (k+1) 1) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hQ) hF) (by norm_num)
    _ = _ := by ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
