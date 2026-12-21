module

public import TrueFourCycleIndependentOffNativeMinimalDisjointTwoExtraStoppedOne
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

def offNativeMinimalTwoExtraWidth (L N i : ℕ) : ℝ :=
  let h := wheelCutDensity N (lowerCommonM₀ N) i
  3456*Real.exp 4*degreeGateModelQ h 1*(N:ℝ)*h^2*
    (degreeAuxMass N i/degreeAuxMass N 0)*((offShortReleaseCutoff L N:ℝ)+2)^12

def offNativeMinimalTwoExtraStoppedScore (equal : Bool) (N d L : ℕ) (base : Offer) (G : Graph) (dial : ℝ) : ℝ :=
  ∑ u∈(range (offShortReleaseCutoff L N+1)).erase 0,∑ k∈range (u+1),∑ a∈range (u-k+1),
    let l := k+a
    let r := k+(u-k-a)
    ∑ z∈offNativeMinimalTwoExtraActualRoster equal N d l r k G base,
      |degreeGateNativeMarkedCoefficient N d G 1 dial z|

/-- The full growing formally disjoint nonminimal sector: one fixed
layout cutoff, one common dial depth, two widths in the full clock volume, paid by the pin quota after one true marker cost. -/
theorem off_native_minimal_two_extra_actual_stopped_all (equal : Bool) (L : ℕ) (base : Offer) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∃ D : ℕ,
    ∀ d≥D+offShortReleaseCutoff L N+1,∀ dial∈Icc (0:ℝ) 1,
    guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
      (fun G=>offNativeMinimalTwoExtraStoppedScore equal N d L base G dial)
      i 0 (physicalCompleteGraph N)≤offNativeMinimalTwoExtraWidth L N i := by
  let a₀ := offShortReleaseCutA
  have ha : 0<a₀ := by norm_num [a₀,offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM]
  have haε : a₀≤2*sharedCutEta := by
    norm_num [a₀,offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [off_native_minimal_two_extra_actual_stopped_one equal L base,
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
  let X := S*((Z:ℝ)/h)
  let K : ℝ := (J:ℝ)+2
  have hn0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hh := wheel_integerCut_corridor hN (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) i hi
  have hlo : (N:ℝ)^a₀≤h := (Real.rpow_le_rpow_of_exponent_le hn1 haε).trans hh.2.2.1
  have hp : 0<h := (Real.rpow_pos_of_pos hn0 _).trans_le hlo
  have hh1 : 1≤h := (Real.one_le_rpow hn1 ha.le).trans hlo
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hp).le
  have hq : 0≤q := by unfold q degreeGateModelQ; positivity
  obtain ⟨_,_,_,_,_,hζ,hη,_,_,hSmall⟩ := hNum h hlo hh.2.2.2
  have hηS : η*S≤1 := by
    let ζ : ℝ := (1+20*(N:ℝ)^(-a₀/4))^2-1
    change 0≤η at hη
    change 0≤ζ at hζ
    change S*(ζ+η+ζ*η)≤1 at hSmall
    nlinarith only [hSmall,mul_nonneg hS hζ,mul_nonneg hS (mul_nonneg hζ hη)]
  have hX : 0≤X := by unfold X; positivity
  have hExp : Real.exp (4*X)≤9*Real.exp 4*h^2 := by
    have hδ : X=S*(1+η) := by unfold X η; ring
    rw [hδ]
    exact off_native_disjoint_full_clock_scalar h η S hh1 hηS
      (by unfold S degreeGateNormHorizon; ring)
  unfold offNativeMinimalTwoExtraStoppedScore
  rw [offShortGuardedFiniteSum]
  let F (u k a : ℕ) := (2:ℝ)^(u+1)*((u-k).choose a:ℝ)*(X^u/(u.factorial:ℝ))
  let p := degreeAuxMass N i/degreeAuxMass N 0
  have hp₀ : 0≤p := by
    have hEnd := (integer_cut_log_and_edges (show 0≤sharedCutEta by norm_num [sharedCutEta])
      (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hN).1
    change (N:ℝ)^(1/2:ℝ)≤(N.choose 2:ℝ)-3*(lowerCommonSteps N:ℝ) at hEnd
    have hiR : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hi
    change 0≤degreeAuxMass N i/degreeAuxMass N 0
    simp only [degreeAuxMass,Nat.cast_zero,mul_zero,sub_zero]
    exact div_nonneg (by linarith only [hEnd,hiR,Real.rpow_nonneg (Nat.cast_nonneg N) (1/2:ℝ)])
      (Nat.cast_nonneg _)
  let C : ℝ := 192*K^11*q*(N:ℝ)*p
  have hC : 0≤C := by unfold C; positivity
  have hP :
      ∀ u∈(range (J+1)).erase 0,∀ k∈range (u+1),∀ a∈range (u-k+1),
      guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
        (fun G=>∑ z∈offNativeMinimalTwoExtraActualRoster equal N d (k+a) (k+(u-k-a)) k G base,
          |degreeGateNativeMarkedCoefficient N d G 1 dial z|)
        i 0 (physicalCompleteGraph N)≤C*F u k a := by
    intro u hu k hk a ha
    have hJ : u≤J := by have := mem_range.mp (mem_erase.mp hu).2; omega
    have hu₀ : 0<u := by have := (mem_erase.mp hu).1; omega
    have hku : k≤u := by have := mem_range.mp hk; omega
    have hau : a≤u-k := by have := mem_range.mp ha; omega
    let l := k+a
    let r := k+(u-k-a)
    have hTotal : l+(r-k)=u := by unfold l r; omega
    have hA : l-k=a := by unfold l; omega
    have hB : l-k+(r-k)=u-k := by unfold l r; omega
    have hBound := hD d hd l r k (by unfold l; omega) (by unfold r; omega)
      (by rwa [hTotal]) (by rwa [hTotal]) dial hDial
    rw [hB,hA,hTotal] at hBound
    refine hBound.trans ?_
    have hUR : (u:ℝ)≤J := by exact_mod_cast hJ
    have hLR : (l:ℝ)≤u := by exact_mod_cast (show l≤u by unfold l; omega)
    have hRR : (r:ℝ)≤u := by exact_mod_cast (show r≤u by unfold r; omega)
    have hG : ((l+1)*(r+1)*u:ℕ)*((u:ℝ)+2)^6*
        (4*(offShortReleaseCutoff L N:ℝ)+2)^2 ≤16*K^11 := by
      push_cast
      have hL : (l:ℝ)+1≤K := by unfold K; linarith
      have hR : (r:ℝ)+1≤K := by unfold K; linarith
      have hU : (u:ℝ)≤K := by unfold K; linarith
      have hU₂ : (u:ℝ)+2≤K := by unfold K; linarith
      have hD₂ : 4*(offShortReleaseCutoff L N:ℝ)+2≤4*K := by unfold K J; linarith
      calc
        _ ≤ (K*K*K)*K^6*(4*K)^2 := by gcongr
        _ = _ := by ring
    unfold C
    have hPrice := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by norm_num : (0:ℝ)≤12)) hq) hn0.le
    have hPrice' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPrice
      hp₀) (show 0≤F u k a by unfold F; positivity)
    unfold F at hPrice' ⊢
    convert hPrice' using 1
    all_goals ring
  refine le_trans (b:=∑ u∈(range (J+1)).erase 0,∑ k∈range (u+1),∑ a∈range (u-k+1),C*F u k a) ?_ ?_
  · apply Finset.sum_le_sum
    intro u hu
    rw [offShortGuardedFiniteSum]
    apply Finset.sum_le_sum
    intro k hk
    rw [offShortGuardedFiniteSum]
    exact Finset.sum_le_sum fun a ha=>hP u hu k hk a ha
  simp only [←Finset.mul_sum]
  have hF (u k a : ℕ) : 0≤F u k a := by unfold F; positivity
  have hClock := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset 0 (range (J+1)))
    (f:=fun u=>∑ k∈range (u+1),∑ a∈range (u-k+1),F u k a)
    (fun u _ _=>Finset.sum_nonneg fun k _=>Finset.sum_nonneg fun a _=>hF u k a)).trans
    (off_native_multi_disjoint_clock_sum J X hX)
  rw [mul_assoc (2:ℝ) ((J:ℝ)+1)] at hClock
  refine (mul_le_mul_of_nonneg_left hClock hC).trans ?_
  have hK : (J:ℝ)+1≤K := by unfold K; linarith
  have hEF := mul_le_mul hK hExp (Real.exp_nonneg _) (by unfold K; positivity)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEF (by norm_num : (0:ℝ)≤2)) hC).trans_eq ?_
  unfold C K offNativeMinimalTwoExtraWidth J q h p
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
