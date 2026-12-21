module

public import TrueFourCycleIndependentOffNativeMinimalDisjointOrdinaryStoppedOne
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

def offNativeMinimalOrdinaryStoppedScore (equal : Bool) (N d L : ℕ) (base : Offer) (G : Graph) (dial : ℝ) : ℝ :=
  ∑ u∈(range (offShortReleaseCutoff L N+1)).erase 0,∑ k∈range (u+1),∑ a∈range (u-k+1),
    let l := k+a
    let r := k+(u-k-a)
    ∑ z∈offNativeMinimalOrdinaryActualRoster equal N d l r k G base,
      |degreeGateNativeMarkedCoefficient N d G 1 dial z|

/-- The full growing shared-formal, equal-actual double-repeat sector: one fixed
layout cutoff, one common dial depth, a single-clock width after
the forced-arm payment and two old labels; the mark uses one real row. -/
theorem off_native_minimal_ordinary_actual_stopped_all (equal : Bool) (L : ℕ) (base : Offer) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∃ D : ℕ,
    ∀ d≥D+offShortReleaseCutoff L N+1,∀ dial∈Icc (0:ℝ) 1,
    guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
      (fun G=>offNativeMinimalOrdinaryStoppedScore equal N d L base G dial)
      i 0 (physicalCompleteGraph N)≤64*((offShortReleaseCutoff L N:ℝ)+2)^9*offNativeNestedLeftStoppedWidth L N i := by
  let a₀ := offShortReleaseCutA
  have ha : 0<a₀ := by norm_num [a₀,offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM]
  have haε : a₀≤2*sharedCutEta := by
    norm_num [a₀,offShortReleaseCutA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [off_native_minimal_ordinary_actual_stopped_one equal L base,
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
  have hExp : Real.exp (2*X)≤3*Real.exp 2*h := by
    have hXZ : 2*X=2*S+2*(η*S) := by unfold X η; ring
    have hSlog : 2*S=Real.log (1+2*h) := by unfold S degreeGateNormHorizon; ring
    rw [hXZ,Real.exp_add,hSlog,Real.exp_log (by positivity)]
    have hE := Real.exp_le_exp.mpr (show 2*(η*S)≤2 by linarith)
    exact (mul_le_mul (show 1+2*h≤3*h by linarith) hE (Real.exp_nonneg _) (by positivity)).trans_eq (by ring)
  unfold offNativeMinimalOrdinaryStoppedScore
  rw [offShortGuardedFiniteSum]
  let F (u k a : ℕ) := (2:ℝ)^(k+1)*((u:ℝ)+1)^6*((u-k).choose a:ℝ)*(X^u/(u.factorial:ℝ))
  let C : ℝ := 192*K^9*q*(N:ℝ)
  have hC : 0≤C := by unfold C; positivity
  have hP :
      ∀ u∈(range (J+1)).erase 0,∀ k∈range (u+1),∀ a∈range (u-k+1),
      guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
        (fun G=>∑ z∈offNativeMinimalOrdinaryActualRoster equal N d (k+a) (k+(u-k-a)) k G base,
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
    have hG : ((l+1)*(r+1)*u:ℕ)*((u:ℝ)+2)^4*
        (4*(offShortReleaseCutoff L N:ℝ)+2)^2 ≤16*K^9 := by
      push_cast
      have hL : (l:ℝ)+1≤K := by unfold K; linarith
      have hR : (r:ℝ)+1≤K := by unfold K; linarith
      have hU : (u:ℝ)≤K := by unfold K; linarith
      have hU₂ : (u:ℝ)+2≤K := by unfold K; linarith
      have hD₂ : 4*(offShortReleaseCutoff L N:ℝ)+2≤4*K := by unfold K J; linarith
      calc
        _ ≤ (K*K*K)*K^4*(4*K)^2 := by gcongr
        _ = _ := by ring
    unfold C
    have hPrice := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by norm_num : (0:ℝ)≤12)) hq) hn0.le
    have hPrice' := mul_le_mul_of_nonneg_right hPrice (show 0≤F u k a by unfold F; positivity)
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
    (off_native_minimal_six_slot_clock_sum J X hX)
  refine (mul_le_mul_of_nonneg_left hClock hC).trans ?_
  have hK : ((J:ℝ)+1)^7≤K^7 := by
    exact pow_le_pow_left₀ (by positivity) (by unfold K; linarith) _
  have hEF := mul_le_mul hK hExp (Real.exp_nonneg _) (by unfold K; positivity)
  have hEF' : 8*((J:ℝ)+1)^7*Real.exp (2*X)≤8*(K^7*(3*Real.exp 2*h)) := by
    rw [mul_assoc (8:ℝ)]
    exact mul_le_mul_of_nonneg_left hEF (by norm_num)
  refine (mul_le_mul_of_nonneg_left hEF' hC).trans_eq ?_
  unfold C K offNativeNestedLeftStoppedWidth J q h
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
