module

public import TrueFourCycleRestorePacketCoverage
public import TrueFourCycleRestoreRawMissingBound
public import TrueFourCycleRestoreActualCellExcessRate
public import TrueFourCycleHigherOffPaidCellAggregate
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset MeasureTheory Set
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookSingleSurvival.IntegerCut JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity.SameM
open scoped Topology Classical BigOperators
noncomputable section

def restoreDoubleLiteralCell (n : ℕ) (v : HigherOffTuple n) (M : Finset (Fin 6))
    (w : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let G := host (physicalCompleteGraph n) w
  if distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
      M=higherOffNativeCell G v ∧ 1∈M ∧ 4∈M then
    nativeRimRestoreTerm (physicalCompleteOffers n) G (nativePrefixMeanDensity n G)
      v.1 v.2.1 v.2.2.1 v.2.2.2
  else 0

theorem eventually_restore_common_guarded_seed_spread :
    ∀ᶠ n : ℕ in atTop,∀ F : Finset Edge,F.card≤6 →
      prob (restorePrefixLaw n)
        (bareSeed (host (physicalCompleteGraph n))
          (fun w=>decide (traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) w)) F)≤
        (higherOffNativePad n)^F.card := by
  have hPad := eventually_shared_c4_padded_corridor (fun n=>(n:ℝ)^(-nativeC4CutA))
    (show 0<nativeC4CutA/4 by have h := native_c4_cut_a_pos; positivity)
    (canonical_row_delta_eventual native_c4_cut_a_pos)
  filter_upwards [hPad,native_terminal_integer_bounds,eventually_higher_off_original_good_prefix
    0 (by norm_num) 48,eventually_ge_atTop (12:ℕ)] with n hPad hI hG hn
  intro F hF
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  obtain ⟨_,_,_,_,_,_,_,hW,_,_⟩ := hI
  obtain ⟨hS,_,_⟩ := hPad _ hW
  obtain ⟨hM,_,_⟩ := integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le
    (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hn
  have hm : 0<lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ) :=
    (Real.rpow_pos_of_pos hn0 _).trans_le hM
  have hCanon : ∀ e∈(physicalCompleteGraph n).toFinset,e.1<e.2 := by
    intro e he
    exact (completeInitial_mem n e.1 e.2).mp (List.mem_toFinset.mp he) |>.1
  have hWidth : 6≤nativeTerminalWidth n := by unfold nativeTerminalWidth; omega
  exact prefix_induced_spread_padded _ _ _ _ _ hn0 hm
    (by positivity : 0≤(n:ℝ)^(-nativeC4CutA)) (by unfold lowerCommonEll; positivity)
    (hG.2.1 (nativeTerminalWidth n)) hCanon hS F (hF.trans hWidth)

set_option maxHeartbeats 850000 in
/-- A full six-edge near-event pays six powers even with absent rim
    bits. This is a true accepted-prefix cell, with no private coupling. -/
theorem eventually_restore_native_double_diagonal_cell :
    ∀ᶠ n : ℕ in atTop,∀ v : HigherOffTuple n,∀ M : Finset (Fin 6),
      mean (restorePrefixLaw n) (fun w=>if higherOffNativeKeep n w then
        |restoreDoubleLiteralCell n v M w| else 0) ≤ 2*(n:ℝ)^(-294/100:ℝ) := by
  filter_upwards [eventually_restore_common_guarded_seed_spread,eventually_higher_off_native_pad,
    eventually_higher_off_native_density_and_capacity,eventually_ge_atTop (12:ℕ)] with n hP hPad hD hn
  intro v M
  let T := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let J := lowerCommonSteps n
  let Λ := restorePrefixLaw n
  let F := M.image (higherOffSixEdges v)
  let r := F.card
  let m := (Finset.univ\higherOffCellLive v F).card
  let p := higherOffNativePad n
  let q := (n:ℝ)^(-49/100:ℝ)
  let seed : PrefixTrace J→Bool := bareSeed (host g)
    (fun w=>decide (traceGood (nativeC4Strong n) 0 g w)) F
  have hr : r≤6 := Finset.card_image_le.trans (by simpa using Finset.card_le_univ M)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn0 : (0:ℝ)<n := by linarith
  have hq : 0≤q := Real.rpow_nonneg hn0.le _
  have hq1 : q≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  by_cases hV : distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2 ∧ 1∈M ∧ 4∈M
  · have hA : higherOffSixEdges v 1∈F := Finset.mem_image.mpr ⟨1,hV.2.1,rfl⟩
    have hB : higherOffSixEdges v 4∈F := Finset.mem_image.mpr ⟨4,hV.2.2,rfl⟩
    have h6 : 6≤r+m := restore_both_diagonal_six_power v F hV.1 hA hB
    have hBound : mean Λ (fun w=>if higherOffNativeKeep n w then
        |restoreDoubleLiteralCell n v M w| else 0) ≤ (2*q^m)*prob Λ seed := by
      unfold mean prob
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w hw=>?_ 
      rw [show ∀ x y : ℝ,(2*q^m)*(x*y)=x*((2*q^m)*y) by intros; ring]
      apply mul_le_mul_of_nonneg_left _ (Λ.weight_nonneg w hw)
      change (if higherOffNativeKeep n w then |restoreDoubleLiteralCell n v M w| else 0) ≤
        (2*q^m)*bit (seed w)
      by_cases hKeep : higherOffNativeKeep n w=true
      · let G := host g w
        have hCan : Canonical G := by
          apply actual_accepted_prefix_host_canonical
          intro e he
          exact (completeInitial_mem n e.1 e.2).mp he |>.1
        have hKeep' := hKeep
        simp only [higherOffNativeKeep,Bool.and_eq_true,decide_eq_true_eq] at hKeep'
        rw [ite_eq_left hKeep]
        by_cases hMask : M=higherOffNativeCell G v
        · have hSeed : restoreRimSeed G v.1 v.2.1 v.2.2.1 v.2.2.2=F :=
            (restore_seed_eq_literal_mask v G hCan).trans (congrArg (fun B=>B.image (higherOffSixEdges v)) hMask.symm)
          have hSub : F ⊆ G.toFinset := by
            rw [←hSeed]
            exact Finset.filter_subset _ _
          have hS : seed w=true := by
            unfold seed bareSeed
            rw [Bool.and_eq_true]
            exact ⟨decide_eq_true hKeep'.1,decide_eq_true hSub⟩
          let b := nativePrefixMeanDensity n G
          obtain ⟨hb0,hbQ,_⟩ := hD _ hCan hKeep'.2
          have hb : b∈Icc (0:ℝ) 1 := ⟨hb0,hbQ.trans hq1⟩
          have hRaw := restore_raw_abs_missing_bound T G b hb v F hSeed
          have hCond : distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
              M=higherOffNativeCell G v ∧ 1∈M ∧ 4∈M := ⟨hV.1,hMask,hV.2⟩
          simp only [G,g] at hCond
          simpa only [restoreDoubleLiteralCell,ite_eq_left hCond,hS,bit,ite_true,mul_one] using
            hRaw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hbQ _) (by norm_num))
        · have hNot : ¬(distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
              M=higherOffNativeCell G v ∧ 1∈M ∧ 4∈M) := fun h=>hMask h.2.1
          simp only [G,g] at hNot
          simp only [restoreDoubleLiteralCell,ite_eq_right hNot,abs_zero]
          by_cases H : seed w=true <;> simp [bit,H,hq]
      · rw [ite_eq_right hKeep]
        by_cases hs : seed w=true <;> simp [bit,hs,hq]
    calc
      _ ≤ (2*q^m)*p^r := hBound.trans (mul_le_mul_of_nonneg_left (hP F hr)
        (mul_nonneg (by norm_num) (pow_nonneg hq _)))
      _ ≤ (2:ℝ)*q^(r+m) := by
        rw [pow_add, mul_comm (q^r) (q^m), ←mul_assoc]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hPad.1 hPad.2 r)
          (mul_nonneg (by norm_num) (pow_nonneg hq m))
      _ ≤ (2:ℝ)*q^6 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hq1 h6) (by norm_num)
      _ = _ := by
        unfold q
        rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le]
        norm_num
  · have hZero (w : PrefixTrace J) : restoreDoubleLiteralCell n v M w=0 := by
      unfold restoreDoubleLiteralCell
      dsimp only
      rw [ite_eq_right (fun h=>hV ⟨h.1,h.2.2⟩)]
    have hMean : mean Λ (fun w=>if higherOffNativeKeep n w then
        |restoreDoubleLiteralCell n v M w| else 0)=0 := by
      unfold mean
      exact sum_eq_zero (fun w _=>by simp [hZero])
    rw [hMean]
    positivity

end
end JSP960.TrueFourCycle
