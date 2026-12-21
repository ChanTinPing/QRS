module

public import TrueFourCycleIndependentOffNativeNestedActualOneCell
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

def offNativeNestedLeftStoppedWidth (L N i : ℕ) : ℝ :=
  let h := wheelCutDensity N (lowerCommonM₀ N) i
  72*Real.exp 2*((offShortReleaseCutoff L N:ℝ)+2)^7*degreeGateModelQ h 1*((N:ℝ)*h)

/-- Sum over all depths up to log² N after saving one physical
width. The same finite length range is used at every actual step.
The single-chain exp(2S)=1+2h is paid once. -/
theorem off_native_nested_left_actual_stopped_all (L : ℕ) (base : Offer) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∃ D : ℕ,
    ∀ d≥D+offShortReleaseCutoff L N+1,∀ dial∈Icc (0:ℝ) 1,
    guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
      (fun G=>∑ r∈range (offShortReleaseCutoff L N+1),∑ l∈range r,
        ∑ z∈offNativeNestedLeftRoster N d l r l G,
          |degreeGateNativeMarkedCoefficient N d G 1 dial z|)
      i 0 (physicalCompleteGraph N)≤offNativeNestedLeftStoppedWidth L N i := by
  let a := offShortReleaseCutA
  have ha : 0<a := by norm_num [a,offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM]
  have haε : a≤2*sharedCutEta := by
    norm_num [a,offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [off_native_nested_left_actual_stopped_one L base,
    hCast.eventually (degree_gate_actual_temporal_numbers ha),eventually_ge_atTop (12:ℕ)] with N hPay hNum hN
  intro i hi
  obtain ⟨D,hD⟩ := hPay i hi
  refine ⟨D,?_⟩
  intro d hd dial hDial
  let J := offShortReleaseCutoff L N
  let h := wheelCutDensity N (lowerCommonM₀ N) i
  let S := degreeGateNormHorizon h
  let q := degreeGateModelQ h 1
  let Z := degreeGateRowRounded (N:ℝ) offShortReleaseCutA h
  let η := (Z:ℝ)/h-1
  let X := 2*S*((Z:ℝ)/h)
  let K : ℝ := (J:ℝ)+2
  have hn0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hh := wheel_integerCut_corridor hN (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) i hi
  have hlo : (N:ℝ)^a≤h := (Real.rpow_le_rpow_of_exponent_le hn1 haε).trans hh.2.2.1
  have hp : 0<h := (Real.rpow_pos_of_pos hn0 _).trans_le hlo
  have hh1 : 1≤h := (Real.one_le_rpow hn1 ha.le).trans hlo
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hp).le
  have hq : 0≤q := by unfold q degreeGateModelQ; positivity
  obtain ⟨_,_,_,_,_,hζ,hη,_,_,hSmall⟩ := hNum h hlo hh.2.2.2
  have hηS : η*S≤1 := by
    let ζ : ℝ := (1+20*(N:ℝ)^(-a/4))^2-1
    change 0≤η at hη
    change 0≤ζ at hζ
    change S*(ζ+η+ζ*η)≤1 at hSmall
    nlinarith only [hSmall,mul_nonneg hS hζ,mul_nonneg hS (mul_nonneg hζ hη)]
  have hX : 0≤X := by unfold X; positivity
  have hExp : Real.exp X≤3*Real.exp 2*h := by
    have hXZ : X=2*S+2*(η*S) := by unfold X η; ring
    have hSlog : 2*S=Real.log (1+2*h) := by unfold S degreeGateNormHorizon; ring
    rw [hXZ,Real.exp_add,hSlog,Real.exp_log (by positivity)]
    have hE := Real.exp_le_exp.mpr (show 2*(η*S)≤2 by linarith)
    exact (mul_le_mul (show 1+2*h≤3*h by linarith) hE (Real.exp_nonneg _) (by positivity)).trans_eq (by ring)
  rw [offShortGuardedFiniteSum]
  have hCell (r : ℕ) (hr : r∈range (J+1)) :
      guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
        (fun G=>∑ l∈range r,∑ z∈offNativeNestedLeftRoster N d l r l G,
          |degreeGateNativeMarkedCoefficient N d G 1 dial z|) i 0 (physicalCompleteGraph N) ≤
      (24*K^7*q*(N:ℝ))*(X^r/(r.factorial:ℝ)) := by
    rw [offShortGuardedFiniteSum]
    have hrN : r≤J := by have := mem_range.mp hr; omega
    have hrR : (r:ℝ)≤(J:ℝ) := by exact_mod_cast hrN
    have hK : 0≤K := by unfold K; positivity
    refine (Finset.sum_le_sum (fun l hl=>hD d hd l r (mem_range.mp hl) hrN dial hDial)).trans ?_
    calc
      _ ≤ ∑ _l∈range r,(24*K^6*q*(N:ℝ))*(X^r/(r.factorial:ℝ)) := by
        apply Finset.sum_le_sum
        intro l hl
        have hlr : (l:ℝ)≤r := by exact_mod_cast (mem_range.mp hl).le
        have hC : ((l+1)*(r+1)*r:ℕ)*((r:ℝ)+2)^3≤K^6 := by
          push_cast
          have hK1 : (l:ℝ)+1≤K := by unfold K; linarith
          have hK2 : (r:ℝ)+1≤K := by unfold K; linarith
          have hK3 : (r:ℝ)≤K := by unfold K; linarith
          have hK4 : (r:ℝ)+2≤K := by unfold K; linarith
          calc
            _ ≤ (K*K*K)*K^3 := by gcongr
            _ = _ := by ring
        have hWeight : 0≤X^r/(r.factorial:ℝ) := by positivity
        change 24 * (((l+1)*(r+1)*r:ℕ):ℝ) * ((r:ℝ)+2)^3 * q * (N:ℝ) *
          (X^r/(r.factorial:ℝ)) ≤ _
        calc
          _ = (24 * ((((l+1)*(r+1)*r:ℕ):ℝ) * ((r:ℝ)+2)^3) * q * (N:ℝ)) *
              (X^r/(r.factorial:ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (show (0:ℝ)≤24 by norm_num)) hq) hn0.le)
            hWeight
      _ = (r:ℝ)*((24*K^6*q*(N:ℝ))*(X^r/(r.factorial:ℝ))) := by simp
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_right (show (r:ℝ)≤K by unfold K; linarith) (by positivity)).trans_eq ?_
        ring
  refine (Finset.sum_le_sum hCell).trans ?_
  rw [←Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left ((Real.sum_le_exp_of_nonneg hX (J+1)).trans hExp)
    (by unfold K; positivity)).trans_eq ?_
  unfold offNativeNestedLeftStoppedWidth K q h J
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
