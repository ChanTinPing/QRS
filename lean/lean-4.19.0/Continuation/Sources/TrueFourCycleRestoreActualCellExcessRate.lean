module

public import TrueFourCycleRestoreExcessRate
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset Set JSP960.BookPrivateCavity JSP960.RemovalProcess JSP960.TerminalInvariants
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.WitnessMass MeasureTheory
open scoped Topology Classical
noncomputable section

abbrev RestoreActualPacket {n : ℕ} (a b c d : Fin n) (F : Finset Edge)
    (w : PrefixTrace (lowerCommonSteps n)) :=
  RestoreRimPrefixPacket a b c d (physicalCompleteOffers n)
    (host (physicalCompleteGraph n) w) F F.card (lowerCommonD n) (3*(n:ℝ)^(-nativeC4CutA/4))

def restoreActualFirstExcessMass {n : ℕ} (a b c d : Fin n) (F : Finset Edge)
    (cfg : ∀ w : PrefixTrace (lowerCommonSteps n),Option (RestoreActualPacket a b c d F w)) : ℝ :=
  let T := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let os := fun w=>restoreExternalSuffix a b c d T (host g w)
  mixedClockMass (prefixLaw T (lowerCommonSteps n) g)
    (fun w=>(PriorityClockLaw.clockMeasure clockMeasure : Measure (OfferType (os w)×Fin 1→ℝ)))
    (fun w=>{x |traceGood (nativeC4Strong n) 0 g w ∧
      ∃ R, cfg w=some R ∧ restorePaidExcess a b c d T (host g w) F F.card
        (lowerCommonD n) (3*(n:ℝ)^(-nativeC4CutA/4)) R x})

def restoreStampConstant : ℝ := (11/10:ℝ)*3^(4*23)*4^(markedTimeExponent 23 5+1)

def restoreTemplateConstant : ℝ :=
  ((2:ℝ)*27^23*7^23*2^26)*(7^26*(Nat.factorial 26:ℝ)*Real.exp 1)

set_option maxHeartbeats 1500000 in
theorem eventually_restore_actual_first_excess_cell_rate :
    ∀ᶠ n : ℕ in atTop, ∀ a b c d : Fin n,∀ F : Finset Edge,3≤F.card → F.card≤5 →
      ∀ cfg : ∀ w : PrefixTrace (lowerCommonSteps n),Option (RestoreActualPacket a b c d F w),
        restoreActualFirstExcessMass a b c d F cfg ≤
          (n:ℝ)^(3/100:ℝ)*(higherOffNativePad n)^(F.card+1) := by
  have hPad := eventually_shared_c4_padded_corridor (fun n=>(n:ℝ)^(-nativeC4CutA))
    (show 0<nativeC4CutA/4 by have h := native_c4_cut_a_pos; positivity)
    (canonical_row_delta_eventual native_c4_cut_a_pos)
  have hη0 : 0<nativeC4CutA/4 := by have h := native_c4_cut_a_pos; positivity
  have hηs := (((tendsto_rpow_neg_atTop hη0).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (3:ℝ)).eventually_lt_const
      (show (3:ℝ)*0<1/10 by norm_num)
  have hAbs := eventual_const_rpow_absorption (c:=restoreTemplateConstant*restoreStampConstant)
    restore_first_excess_exponent_small
  filter_upwards [hPad,hηs,hAbs,native_terminal_integer_bounds,eventually_higher_off_native_pad,
    eventually_higher_off_original_good_prefix 0 (by norm_num) 48,eventually_ge_atTop (12:ℕ)]
    with n hPad hηs hAbs hI hP hG hn
  intro a b c d F hF0 hF1 cfg
  let T := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let D := lowerCommonD n
  let p := higherOffNativePad n
  let η := 3*(n:ℝ)^(-nativeC4CutA/4)
  let m := F.card
  let α := ((2*23*m:ℕ):ℝ)*((1+η)^2*timeBudget D)
  let N := (27^3:ℝ)*(n:ℝ)*m
  let β := (1+2*D)^(4*23)
  let A := (2:ℝ)*27^23*((m+2:ℕ):ℝ)^23*2^26
  let R := ((m+2:ℕ):ℝ)^26*(Nat.factorial 26:ℝ)*Real.exp 1
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn0 : (0:ℝ)<n := by linarith
  have hη : 0≤η := by unfold η; positivity
  have hη1 : η≤1/10 := by
    have hh : 3*(n:ℝ)^(-(nativeC4CutA/4)) < 1/10 := hηs
    simpa only [η,neg_div] using hh.le
  obtain ⟨_,hUp,_,_,_,_,_,hW,_,_⟩ := hI
  obtain ⟨hS,hD0,hCap⟩ := hPad _ hW
  have hD : 0<D := by change 2≤D at hD0; linarith
  obtain ⟨hM,_,_⟩ := integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le
    (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hn
  have hm : 0<lowerCommonM₀ n-3*(H:ℝ) := (Real.rpow_pos_of_pos hn0 _).trans_le hM
  have hCanon : ∀ e∈g.toFinset,e.1<e.2 := by
    intro e he
    exact (completeInitial_mem n e.1 e.2).mp (List.mem_toFinset.mp he) |>.1
  have hSer := restore_guarded_rim_first_excess_series a b c d T g (nativeC4Strong n) H hn0 hm
    (by positivity : 0≤(n:ℝ)^(-nativeC4CutA)) (by unfold lowerCommonEll; positivity)
    (hG.2.1 (nativeTerminalWidth n)) hCanon hS F hF0 hF1 m (by dsimp [m]; omega) hF1 hD hη cfg
  have hShift : restoreActualFirstExcessMass a b c d F cfg ≤
      A*R*((n:ℝ)*p^(m+3)*(β*Real.exp (Real.exp 1*(N*p^2*α)))) := by
    have hN : ((27^3*n*m : ℕ) : ℝ) = N := by
      unfold N
      push_cast
      norm_num
    have hA : ((2*n*27^23*(m+2)^23*2^26 : ℕ) : ℝ) = A*(n:ℝ) := by
      unfold A
      push_cast
      generalize ((m:ℝ)+2)^23 = w
      ring
    refine hSer.trans_eq ?_
    change β*p^(m+3)*((2*n*27^23*(m+2)^23*2^26 : ℕ) : ℝ) *
      (R*Real.exp (Real.exp 1*(((27^3*n*m : ℕ) : ℝ)*p^2*α))) = _
    rw [hA,hN]
    ac_rfl
  have hSmall : (m+2:ℕ)≤7 := by dsimp [m]; omega
  have hM7 : ((m+2:ℕ):ℝ)≤7 := by exact_mod_cast hSmall
  have hConst : A*R≤restoreTemplateConstant := by
    unfold restoreTemplateConstant A R
    gcongr
  have hSum0 : 0≤(n:ℝ)*p^(m+3)*(β*Real.exp (Real.exp 1*(N*p^2*α))) := by
    have hp' : 0≤p := hP.1
    positivity
  have hStamp := restore_first_excess_stamp_numeric (n:ℝ) p D η hn1 hP.1 hD0 hUp hCap hη hη1 m hF1 m
  calc
    _ ≤ (restoreTemplateConstant*restoreStampConstant)*
        (n:ℝ)^(2*sharedCutEta*(markedTimeExponent 23 5+1))*p^(m+1) := by
      refine (hShift.trans (mul_le_mul_of_nonneg_right hConst hSum0)).trans ?_
      refine (mul_le_mul_of_nonneg_left hStamp (by unfold restoreTemplateConstant; positivity)).trans_eq ?_
      change restoreTemplateConstant*(restoreStampConstant*
        (n:ℝ)^(2*sharedCutEta*(markedTimeExponent 23 5+1))*p^(m+1)) = _
      ac_rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right hAbs (pow_nonneg hP.1 _)

end
end JSP960.TrueFourCycle
