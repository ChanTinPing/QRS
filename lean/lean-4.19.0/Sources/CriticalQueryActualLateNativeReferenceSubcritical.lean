module

public import CriticalQueryActualLateNativeReferenceLongCoreVeto
public import CriticalQueryActualLateNativeLongCoreProduction
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Real FIFO Predictable Poissonization Reference JSP960.BookJointSurvival.Timeline
open JSP960.TerminalDegreeAdaptive JSP960.CodegreeMomentAssembly
open scoped Topology Classical
noncomputable section

theorem native_reference_TF_subcritical_denominator (r : ℕ) (q : ℝ)
    (hq : 0<q) (h1 : q<1) (hν : (r:ℝ)*q≤1) :
    5/6≤eventProb (bitField (E:=Finset (Fin r)) q hq.le h1.le)
      (erTriangleFree (univ : Finset (Fin r))) := by
  classical
  let P := bitField (E:=Finset (Fin r)) q hq.le h1.le
  let R := (univ : Finset (Fin r))
  let A := fun t : Finset (Fin r)=>allPresent (triangleMask t)
  let TF := erTriangleFree R
  have he : (fun x=>¬TF x)=(fun x=>∃ i∈triangleRoster R,A i x) := by
    funext x
    simp [TF,erTriangleFree,avoids,A]
  have hA (i : Finset (Fin r)) (hi : i∈triangleRoster R) : eventProb P (A i)=q^3 := by
    rw [eventProb_all_present,triangleMask_card hi]
  have hS : (triangleRoster R).card=r.choose 3 := by
    unfold triangleRoster
    rw [card_powersetCard,card_univ,Fintype.card_fin]
  have hB := eventProb_union_le P (triangleRoster R) A
  rw [←he,sum_congr rfl hA,sum_const,hS,nsmul_eq_mul] at hB
  have hRaw := Nat.choose_le_pow_div (α:=ℝ) 3 r
  norm_num at hRaw
  have hSum := mul_le_mul_of_nonneg_right hRaw (pow_nonneg hq.le 3)
  have hν := pow_le_pow_left₀ (show 0≤(r:ℝ)*q by positivity) hν 3
  rw [mul_pow,one_pow] at hν
  have hP := probability_compl_sum P TF
  change eventProb P TF+eventProb P (fun x=>¬TF x)=1 at hP
  linarith only [hP,hB,hSum,hν]

set_option maxHeartbeats 3100000 in
theorem native_0795_reference_forest_gate_long_core
    (t ε : ℝ) (hε : 0<ε) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n,
    let R := √(n:ℝ)
    let a := (159/200:ℝ)
    let G := terminalSampleHost n z
    let r := nativeDensityTunedSize n z t
    let T := nativeDensityTunedHorizon n a
    let q := nativeActualTerminalQ n z
    terminalHostDegreeBad n z=false → nativeFIFOSpectralBad n z=false →
    nativeActualTerminalEnergy n z≤R^(3+nativeCriticalEnergyTolerance a/4) →
    ∀ (j : ℕ) (hr : r≤(univ : Finset (Fin n)).card), j≤T →
    ∀ w : Path (IntegerAction n×OrderedArrival n (Fin n)) j,
      0<(orderedTrueTape G n j (initCanonical univ r hr)).mass w →
      firstLateEmpty (nativeLateStart T) j (mapPath Prod.fst j w)=some j →
      let F := orderedForwardCursor G n j (initCanonical univ r hr) w
      ∀ (hq : 0<q) (h1 : q<1),
      let Q := nativeERResidualLabelledLaw F.quota q hq h1
      let key := nativeLabelledCycleKey F.quota (nativeResidualCoreLengths0795 n)
      eventProb Q (fun E=>¬nativeCycleOutsideAcyclic F.quota (key E) E)≤R^(-c) := by
  have hs : Tendsto (fun n : ℕ=>√(n:ℝ)) atTop atTop := by
    simp_rw [Real.sqrt_eq_rpow]
    exact (tendsto_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [native_tuned_stopped_hole_density (159/200) t ε (by norm_num) (by norm_num) hε,
    hs.eventually (native_long_core_0795_numbers c),hs.eventually (eventually_ge_atTop (2:ℝ))] with n hGap hN hR
  intro z
  dsimp only
  intro hG hSpec hU j hr hj w hw hstop
  let G := terminalSampleHost n z
  let r := nativeDensityTunedSize n z t
  let F := orderedForwardCursor G n j (initCanonical univ r hr) w
  let q := nativeActualTerminalQ n z
  let R := √(n:ℝ)
  intro hq h1
  obtain ⟨_,_,hLow,_,_⟩ := hGap z hG hSpec hU j hr hj w hw hstop
  let ν := (F.quota:ℝ)*q
  have hLow' : R^(-41/200:ℝ)/128≤1-ν := by
    have h : R^(-41/200:ℝ)/64≤1-ν := by
      simpa only [R,show (159/200:ℝ)-1= -41/200 by norm_num] using hLow
    exact (by linarith only [Real.rpow_nonneg (show 0≤R by positivity) (-41/200:ℝ)] :
      R^(-41/200:ℝ)/128≤R^(-41/200:ℝ)/64).trans h
  have hν : 0≤ν := by unfold ν; positivity
  have hν' : ν<1 := by
    have hp : 0<R^(-41/200:ℝ)/128 := by unfold R; positivity
    linarith only [hp,hLow']
  have h := native_reference_labeled_long_core F.quota (nativeResidualCoreCut0795 n) q
    (5/6) hq h1 hν' (by norm_num) (native_reference_TF_subcritical_denominator _ _ hq h1 hν'.le)
  refine h.trans ?_
  have hR2 : (6/5:ℝ)≤R^2 := by
    change 2≤R at hR
    nlinarith only [hR,mul_nonneg (show 0≤R-2 by linarith) (show 0≤R+2 by linarith)]
  have hCeil : R^(21/100:ℝ)≤(nativeResidualCoreCut0795 n:ℝ) := Nat.le_ceil _
  have hnum := hN (nativeResidualCoreCut0795 n) (6/5) ν (by norm_num) hR2 hCeil hν hLow'
  have hEq : ν^(nativeResidualCoreCut0795 n+1)/(1-ν)/(5/6)=
      (6/5)*ν^(nativeResidualCoreCut0795 n+1)/(1-ν) := by ring
  exact hEq.le.trans hnum

#print axioms native_0795_reference_forest_gate_long_core
end
end JSP960.CriticalQuery.FixedSample

