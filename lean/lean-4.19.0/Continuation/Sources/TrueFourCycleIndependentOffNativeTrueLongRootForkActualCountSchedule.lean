module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkActualDirectionCount
public import TrueFourCycleIndependentOffNativeTrueLongRootForkActualCoefficientSchedule
public import TrueFourCycleLongInjectiveActualSpectralWidth
public import TrueFourCycleLongInjectiveActualWindowRate
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set Real JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

theorem off_long_root_actual_clock_room (N : ℕ) (hN : 12≤N) :
    longInjectiveMiddleLogCut N 10+1≤longInjectiveMiddleLogCut N 11 := by
  let x := (N:ℝ)
  let A := ((36*Real.exp 2+10)/Real.log 2)*Real.log x
  let B := ((36*Real.exp 2+11)/Real.log 2)*Real.log x
  have hx2 : (2:ℝ)≤x := by
    change (2:ℝ)≤(N:ℝ)
    exact_mod_cast (show 2≤N by omega)
  have hL : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hRatio : 1≤Real.log x/Real.log 2 :=
    (le_div_iff₀ hL).mpr (by simpa using Real.log_le_log (by norm_num : (0:ℝ)<2) hx2)
  have hBA : B-A=Real.log x/Real.log 2 := by unfold B A; ring
  have hA : 0≤A := by unfold A; exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have hAB : A+1≤B := by linarith only [hRatio,hBA]
  have hC : ((⌈A⌉₊:ℕ):ℝ)<(⌈B⌉₊:ℕ) :=
    (Nat.ceil_lt_add_one hA).trans_le (hAB.trans (Nat.le_ceil B))
  exact (show ⌈A⌉₊<⌈B⌉₊ by exact_mod_cast hC)

def offLongRootGeomError (N i q : ℕ) : ℝ :=
  let J := longInjectiveMiddleLogCut N 11
  let ξ := longInjectiveLinkWindowError N i q J
  ξ+4*((J:ℝ)+3)^2*longInjectiveDelta N i

/-- Genuine normalized clean cardinal uniformly on the actual live
directed roots and retained length cells. The numerical comparison
window is enlarged by one seam, without changing the signed roster. -/
theorem off_long_root_actual_count_schedule (r : ℕ) :
    ∃ q : ℕ,∀ᶠ N : ℕ in atTop,∀ i G,offLongRootJointGuard r N i G →
      ∀ L≥2*(q+1),∀ t∈offNativeRootForkLongLengths (longInjectiveMiddleLogCut N 10) L,
      ∀ xs∈offLongRootLiveDirections N G,
        |((offLongRootOrientedFibre N t.1 t.2 G xs.1 xs.2).card:ℝ)/
            (sharedBFLD N i)^(t.1+t.2)-sharedBFLp N i| ≤
          offLongRootGeomError N i q * sharedBFLp N i := by
  let a := offShortReleaseCutA
  have ha : 0<a := by norm_num [a,offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM]
  have haε : a/4≤2*sharedCutEta := by norm_num [a,offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  obtain ⟨q,hSpec⟩ := eventually_longInjective_actual_spectral_width ha haε
  have hv : 0<offLongRootV := by norm_num [offLongRootV,longInjectiveGradGain,
    terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have hvg : offLongRootV<longInjectiveGamma := by norm_num [offLongRootV,longInjectiveGradGain,
    longInjectiveGamma,longInjectiveEta,longInjectiveSlack,terminalUniformDegreeExponent,
    terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  refine ⟨q,?_⟩
  filter_upwards [hSpec,off_long_root_actual_clock_numbers,
    eventually_longInjective_actual_window_rate q 11 (by norm_num) offLongRootV hv hvg,
    eventually_ge_atTop (12:ℕ)] with N hSpec hClock hWindow hN
  intro i G hg L hL t ht xs hxs
  let z : TrackingState := ⟨G,i,fun _=>0,fun _=>0⟩
  let J := longInjectiveMiddleLogCut N 10
  let J' := longInjectiveMiddleLogCut N 11
  let ξ := longInjectiveLinkWindowError N i q J'
  let δ := longInjectiveDelta N i
  let h := sharedBFLD N i
  let p := sharedBFLp N i
  have hi : i≤sharedBFLH N := hg.2.1.1.1
  obtain ⟨_,hShape,hStrip⟩ :=
    (sharedBFLBeforeStrips_iff N canonicalBFLM longInjectiveGamma z).mp hg.2.1.1
  have hDegree : ¬longInjectiveDegreeBad N z := hg.2.1.2
  have hOld : t4ActualGood N a i G := hg.1.2.1
  have hG : G.Sublist (physicalCompleteGraph N) := hg.1.2.2
  obtain ⟨hρ,hLarge,hWheel⟩ := hSpec i hi G hOld
  obtain ⟨hδ,hD0,hD1,hBase,hSmall,hξ,_⟩ := hWindow i hi
  obtain ⟨_,_,_,_,_,_,_,hInv,_,_⟩ := hClock i hi
  have hMix := longInjective_actual_nominal_link_window N hN z hi hShape hStrip hDegree q J'
     (2*(N:ℝ)^(-longInjectiveWheelDecay a)) hρ hδ.1 (hδ.2.trans (by norm_num))
     hD0 hD1 hBase hξ hSmall hLarge hWheel
  have hClip : t.1+t.2≤J := (mem_filter.mp (mem_filter.mp ht).1).2
  have hLong : L<t.1∨L<t.2 := (mem_filter.mp ht).2
  have hRoom : J+1≤J' := off_long_root_actual_clock_room N hN
  have hMin : 2≤t.1+t.2 := by omega
  have hQ : 2*(q+1)≤t.1+t.2+1 := by omega
  have H := off_long_root_actual_direction_count N hN z hi hG q J t.1 t.2 hMin hQ hClip ξ
    (fun x=>⟨fun k hk hk' v w=>(hMix x).1 k hk (hk'.trans hRoom) v w,
      fun k hk hk' v w=>(hMix x).2.1 k hk (hk'.trans hRoom) v w,
      fun k hk hk' v w=>(hMix x).2.2 k hk (hk'.trans hRoom) v w⟩) xs hxs
  refine H.trans ?_
  have hp : 0<p := longInjective_density_pos hN hi
  have hCast : ((t.1+t.2+1:ℕ):ℝ)≤(J':ℝ)+3 := by
    push_cast
    exact_mod_cast (show t.1+t.2+1≤J'+3 by omega)
  have hGeom : 4*((t.1+t.2+1:ℕ):ℝ)^2/h≤4*((J':ℝ)+3)^2*δ := by
    rw [div_eq_mul_inv]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hCast _) (by norm_num)
    · simpa only [one_div] using hInv
  change p*(ξ+4*((t.1+t.2+1:ℕ):ℝ)^2/h)≤(ξ+4*((J':ℝ)+3)^2*δ)*p
  calc
    _ ≤ p*(ξ+4*((J':ℝ)+3)^2*δ) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hGeom ξ) hp.le
    _ = _ := mul_comm _ _

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
