module

public import TrueFourCycleRestoreActualCalibrationMean
public import TrueFourCycleRestoreHomogeneousExtensionRoster
public import TrueFourCycleRestoreFinalTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.OffPathTiming JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open scoped Topology Classical BigOperators
noncomputable section

theorem restore_calibration_exponent_window :
    0<nativeC4CutA/4 ∧ nativeC4CutA/4≤44/100 := by
  have hp := native_c4_cut_a_pos
  have h := native_c4_cut_a_thin
  have hη : sharedCutEta=(1/10000000000:ℝ) := rfl
  rw [hη] at h
  constructor <;> linarith only [hp,h]

set_option maxHeartbeats 850000 in
theorem restore_actual_calibration_joint_annealed
    (ref : ∀ n,RestoreAxisCellFamily n)
    (hRef : ∀ᶠ n : ℕ in atTop,∀ v : HigherOffTuple n,∀ M : Finset (Fin 6),
      RestorePackedCellWitness n v M (ref n v M)) :
    ∀ᶠ n : ℕ in atTop,
      mean (restorePrefixLaw n) (fun w=>if restoreCommonGuard n w then
        |restorePackedAxisTotal (ref n) w-
          cycleFold (restoreHomogeneousAxisTrim n (host (physicalCompleteGraph n) w))| else 0) ≤
      3000000000*(n:ℝ)^(3/2-nativeC4CutA/4) := by
  filter_upwards [eventually_restore_calibration_mask_mean,hRef,native_terminal_integer_bounds,
    eventually_ge_atTop (12:ℕ)] with n hCell hRef hNum hn
  let γ := nativeC4CutA/4
  let N := (n:ℝ)
  let D := lowerCommonD n
  let p := t4CutP n
  let Q := benchmark D 1
  let ε := 3*N^(-γ)
  let B := 12288000*ε*p^5*Q^4*(Real.sqrt D)⁻¹+4*N^(-294/100:ℝ)
  let E (w : PrefixTrace (lowerCommonSteps n)) := restorePackedAxisTotal (ref n) w-
      cycleFold (restoreHomogeneousAxisTrim n (host (physicalCompleteGraph n) w))
  have hN : 0<N := by
    change (0:ℝ) < (n:ℝ)
    exact_mod_cast (show 0<n by omega)
  have hN1 : 1≤N := by
    change (1:ℝ) ≤ (n:ℝ)
    exact_mod_cast (show 1≤n by omega)
  have hD : 0<D := by have h := hNum.1; linarith
  have hp : 0<p := (restore_cut_fraction_bounds n hn).2.1
  have hScaled := restore_benchmark_quartic_dimensional_scale N p D hN hp rfl
  have hBound : mean (restorePrefixLaw n) (fun w=>if restoreCommonGuard n w then |E w| else 0)≤
      ∑ _ : HigherOffTuple n, ∑ _ : Finset (Fin 6), B :=
    higher_off_accepted_abs_roster_aggregate (restorePrefixLaw n) (restoreCommonGuard n)
      (fun w v M=>ref n v M w-restoreHomogeneousTrimCell n v M w) E
      (fun (_ : HigherOffTuple n) (_ : Finset (Fin 6))=>B)
      (fun w _ _=>by
        unfold E
        rw [restore_homogeneous_trim_roster_exact n hD w,restorePackedAxisTotal,
          ←Finset.sum_sub_distrib]
        exact sum_congr rfl (fun _ _=>(Finset.sum_sub_distrib _ _).symm))
      (fun v M => by
        simpa only [B, ε, γ, N, D, p, Q, neg_div] using hCell v M (ref n v M) (hRef v M))
  refine hBound.trans ?_
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_finset,Nat.cast_mul,Nat.cast_pow]
  have hSum : N*(N*(N*N))*(64*B)=64*(N^4*B) := by ring
  rw [show ((2:ℕ):ℝ)^6 = 64 by norm_num]
  change N*(N*(N*N))*(64*B)≤_
  rw [hSum]
  have hQpart : N^4*(12288000*ε*p^5*Q^4*(Real.sqrt D)⁻¹)≤12288000*ε*N^(3/2:ℝ) := by
    calc
      _ = (12288000*ε)*(N^4*p^5*Q^4*(Real.sqrt D)⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hScaled (by positivity)
  have hCenter : N^4*(4*N^(-294/100:ℝ))=4*N^(106/100:ℝ) := by
    rw [←Real.rpow_natCast N 4]
    calc
      _ = 4*(N^(4:ℝ)*N^(-294/100:ℝ)) := by ring
      _ = _ := by rw [←Real.rpow_add hN]; norm_num
  obtain ⟨_,hγ⟩ := restore_calibration_exponent_window
  change γ ≤ (44/100:ℝ) at hγ
  have hCenter' : N^(106/100:ℝ)≤N^(3/2-γ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hγ])
  have hLead : ε*N^(3/2:ℝ)=3*N^(3/2-γ) := by
    unfold ε
    rw [mul_assoc,←Real.rpow_add hN,show -γ+3/2=3/2-γ by ring]
  unfold B
  rw [mul_add (N^4),hCenter]
  rw [show 12288000*ε*N^(3/2:ℝ)=12288000*(ε*N^(3/2:ℝ)) by ring,hLead] at hQpart
  have hn0 : 0≤N^(3/2-γ) := Real.rpow_nonneg hN.le _
  linarith only [hQpart,hCenter',hn0]

/-- Restorative signed residue on the actual accepted rank. All five
    remainders now use the same law and same selected packed witness. -/
theorem restore_actual_prefix_raw_residual_tail :
    Tendsto (fun n=>prob (restorePrefixLaw n) (restoreRawResidualBad n)) atTop (𝓝 0) := by
  obtain ⟨f,h⟩ := restore_same_actual_packed_witness
  have hRef : ∀ᶠ n : ℕ in atTop,∀ v : HigherOffTuple n,∀ M : Finset (Fin 6),
      RestorePackedCellWitness n v M (f n v M) := h.mono fun _ hn v M=>(hn v M).1
  have hCouple : ∀ᶠ n : ℕ in atTop,∀ v : HigherOffTuple n,∀ M : Finset (Fin 6),
      mean (restorePrefixLaw n) (fun w=>if higherOffNativeKeep n w then
        |restoreActualOneDiagMaskRaw n v M w-f n v M w| else 0)≤8*(n:ℝ)^(-291/100:ℝ) :=
    h.mono fun _ hn v M=>(hn v M).2
  obtain ⟨hγ,hγ'⟩ := restore_calibration_exponent_window
  apply restore_actual_raw_residual_of_guarded_means f 3000000000 (nativeC4CutA/4) hγ hCouple
    (restore_actual_calibration_joint_annealed f hRef)
  filter_upwards [eventually_restore_homogeneous_extension_mean,eventually_ge_atTop (1:ℕ)] with n hn hN
  have hN1 : (1:ℝ)≤n := by exact_mod_cast hN
  have hE : (n:ℝ)^(106/100:ℝ)≤(n:ℝ)^(3/2-nativeC4CutA/4) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hγ'])
  refine hn.trans ((mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ)≤1408)).trans ?_)
  exact mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg (by positivity : 0≤(n:ℝ)) _)

/-- No additional probabilistic premise: the literal same-forecast
    restored sector is at least 13/5 at the original accepted thin cut,
    in the one-sided high-probability sense. This is not the OFF limit. -/
theorem original_jsp960_restore_at_least_thirteen_fifths :
    Tendsto (fun n=>prob (restorePrefixLaw n) (fun w=>decide
      (prefixNaturalRestore n (host (physicalCompleteGraph n) w)<(13/5:ℝ)))) atTop (𝓝 0) := by
  apply restore_literal_prefix_threshold_of_residual (a:=nativeC4CutA)
  · exact native_c4_cut_a_pos
  · unfold nativeC4CutA canonicalBFLError
    have h : 0<canonicalBFLGamma := by
      have hp := native_c4_cut_a_pos
      unfold nativeC4CutA canonicalBFLError at hp
      linarith only [hp]
    linarith only [h]
  · exact restore_actual_prefix_raw_residual_tail

end
end JSP960.TrueFourCycle
