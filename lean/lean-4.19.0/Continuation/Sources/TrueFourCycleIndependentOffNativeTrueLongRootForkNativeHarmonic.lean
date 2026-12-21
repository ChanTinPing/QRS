module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkAcceptedTail
public import BookPrivateCavitySameMStaticTrueDegreeGateHostScaledMassGrid
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators Topology
noncomputable section

def offLongRootNativeHarmonic (C γ : ℝ) (N i : ℕ) : ℝ :=
  (N:ℝ)^(3/2:ℝ)*(C*(N:ℝ)^(-γ))/(lowerCommonM₀ N-3*(i:ℝ))

/-- The literal accepted index advances by three physical edges.
A uniform polynomial slack pays this exact harmonic sum, including
any deterministic .15 masking by a smaller pointwise price. -/
theorem off_long_root_native_harmonic_small (C γ : ℝ) (hC : 0≤C)
    (hγ : 0<γ) :
    Tendsto (fun N => (∑ i∈range (lowerCommonSteps N),offLongRootNativeHarmonic C γ N i)/
      (N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  have hNat : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLittle := hNat.eventually ((isLittleO_log_rpow_atTop (show 0<γ/2 by positivity)).bound
    (show (0:ℝ)<1 by norm_num))
  have hLim := ((tendsto_rpow_neg_atTop (show 0<γ/2 by positivity)).comp hNat).const_mul C
  rw [mul_zero] at hLim
  apply squeeze_zero' _ _ hLim
  · filter_upwards [eventually_ge_atTop (12:ℕ)] with N hN
    have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    obtain ⟨hm,_,_⟩ := integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le
      (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hN
    have hm' : 0<lowerCommonM₀ N-3*(lowerCommonSteps N:ℝ) :=
      (Real.rpow_pos_of_pos hN0 _).trans_le (by simpa [lowerCommonM₀,lowerCommonSteps] using hm)
    unfold offLongRootNativeHarmonic
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro i hi
    have hi' : (i:ℝ)≤lowerCommonSteps N := by exact_mod_cast (mem_range.mp hi).le
    exact div_nonneg (by positivity) (by linarith)
  · filter_upwards [hLittle,eventually_ge_atTop (12:ℕ)] with N hlog hN
    have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    have hN0 := zero_lt_one.trans_le hN1
    let M := lowerCommonM₀ N
    let H := lowerCommonSteps N
    obtain ⟨hm,_,hmLog⟩ := integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le
      (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hN
    have hm' : 0<M-3*(H:ℝ) :=
      (Real.rpow_pos_of_pos hN0 _).trans_le (by simpa [M,H,lowerCommonM₀,lowerCommonSteps] using hm)
    have hmLog' : Real.log M-Real.log (M-3*(H:ℝ))≤(1/2:ℝ)*Real.log (N:ℝ) := by
      simpa [M,H,lowerCommonM₀,lowerCommonSteps] using hmLog
    have hLogN : Real.log (N:ℝ)≤(N:ℝ)^(γ/2) := by
      simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hN1),
        abs_of_nonneg (Real.rpow_nonneg hN0.le _),one_mul] using hlog
    have hH := bflNoise_harmonic_mass M H hm'
    have hHar : (∑ i∈range H,1/(M-3*(i:ℝ)))≤(N:ℝ)^(γ/2) := by
      refine hH.trans ?_
      linarith only [hmLog',hLogN,Real.log_nonneg hN1]
    calc
      _ = (C*(N:ℝ)^(-γ))*(∑ i∈range H,1/(M-3*(i:ℝ))) := by
        unfold offLongRootNativeHarmonic
        rw [Finset.sum_div,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        have hpos : (N:ℝ)^(3/2:ℝ)≠0 := (Real.rpow_pos_of_pos hN0 _).ne'
        rw [div_right_comm, mul_div_cancel_left₀ _ hpos, one_div, div_eq_mul_inv]
      _ ≤ (C*(N:ℝ)^(-γ))*(N:ℝ)^(γ/2) :=
        mul_le_mul_of_nonneg_left hHar (by positivity)
      _ = _ := by rw [mul_assoc,←Real.rpow_add hN0]; congr 2; ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
