module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeReciprocal
public import TrueFourCycleOpenWedgeFullNamedPrefix
public import TrueFourCycleNativeLateLongNamedEffectivePrefix
public import TrueFourCycleOpenWedgeNamedCanonicalSum
@[expose] public section

/-! At the same accepted prefix and common logical depth, the
complete named sector pays the exact induced-core spread and raw
tail. No named activation event is postselected. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators
noncomputable section
set_option maxRecDepth 5000
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P
local instance (N L v a b : ℕ) : Fintype (ValidAnchoredInitialLink N L v a b) := Fintype.ofFinite _

set_option maxHeartbeats 20000000 in
theorem eventually_native_open_wedge_exterior_full_stopped_named_sum (W : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (v a c A : ℕ),A≤2*nativeTerminalDepth n+1 →
      ∀ cfg : (∀ k : Fin A,∀ y : ValidAnchoredInitialLink n (k.val+1) v a c,
        OpenWedgeNamedActualCfg n T (k.val+1) v y.val.val),
      (∑ k : Fin A,if 2≤k.val+1 then
          (∑ y : ValidAnchoredInitialLink n (k.val+1) v a c,
            nativeOpenWedgeFullNamedPrefixMass n T (k.val+1) v y.val.val (cfg k y))
        else 0)≤(n:ℝ)^(-7/4:ℝ)+(n:ℝ)^(-W) := by
  classical
  let a₀ := nativeC4CutA
  let δ (n : ℕ) := (n:ℝ)^(-a₀)
  have ha : 0<a₀ := native_c4_cut_a_pos
  have hδ := canonical_row_delta_eventual ha
  have hP := eventual_const_rpow_absorption (c:=8) (a:=2*sharedCutEta) (b:=1) (by norm_num [sharedCutEta])
  filter_upwards [eventually_native_open_wedge_named_actual_prefix_sum_scaled,
    eventually_native_open_wedge_full_named_prefix_le_paid_plus_supported_raw,
    eventually_native_long_raw_roster_tail W,hδ,
    eventually_shared_c4_padded_corridor δ (show 0<a₀/4 by positivity) hδ,
    eventually_open_wedge_padded_reciprocal δ (show 0<nativeC4CutA/4 by positivity) hδ,
    eventually_native_six_width,native_terminal_integer_bounds,eventually_native_c4_base_data,
    eventually_ge_atTop (12:ℕ),hP]
    with n hPaid hComp hRaw hδn hCorr hRec hW hInt hBase hn hP
  intro T v a c A hA cfg
  let all := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let Q := prefixLaw all H g
  let good := nativeC4Strong n
  let q := nativeTerminalDepth n
  let cap := nativeSixWidth n
  let D := lowerCommonD n
  let p := paddedPrefixDensity cap H n (lowerCommonM₀ n) (δ n) (lowerCommonEll n)
  let cost := actualNativeLongRawCost n
  have hCost : 0≤cost := by unfold cost actualNativeLongRawCost; positivity
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  obtain ⟨hm,_,_⟩ := integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le
    (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hn
  have hm' : 0<lowerCommonM₀ n-3*(H:ℝ) := (Real.rpow_pos_of_pos hN _).trans_le hm
  have hM : 0<lowerCommonM₀ n := by linarith only [hm',Nat.cast_nonneg (α:=ℝ) H]
  have hell : 0≤lowerCommonEll n := by unfold lowerCommonEll; positivity
  have hTrack := shared_c4_induced_tracker_all_caps cap all g (nativeC4Base n) hBase hm'
  have hCanon : ∀ e∈g.toFinset,e.1<e.2 := fun e he =>
    ((completeInitial_mem n e.1 e.2).mp (List.mem_toFinset.mp he)).1
  obtain ⟨hSmall,_,hRel⟩ := hCorr cap hW
  have hp : 0≤p := by
    unfold p paddedPrefixDensity
    exact mul_nonneg (div_nonneg hm'.le hM.le) (Real.exp_nonneg _)
  have hDen : (n:ℝ)*p^2≤2*D := hRel.trans
    (mul_le_mul_of_nonneg_right (by norm_num : (11/10:ℝ)≤2) (by linarith : 0≤lowerCommonD n))
  have hp₁ : p≤1 := by
    have hG : 2*D≤(n:ℝ) := by
      rw [Real.rpow_one] at hP
      exact (show 2*D≤_ by linarith only [hInt.2.1]).trans hP
    have hh : (n:ℝ)*p^2≤(n:ℝ)*1^2 := by rw [one_pow,mul_one]; exact hDen.trans hG
    exact (pow_le_pow_iff_left₀ hp zero_le_one (by decide : 2≠0)).mp (le_of_mul_le_mul_left hh hN)
  let F (k : Fin A) : ℝ := if 2≤k.val+1 then
    (∑ y : ValidAnchoredInitialLink n (k.val+1) v a c,
      nativeOpenWedgeNamedPrefixMass n T (k.val+1) v y.val.val (cfg k y)) else 0
  obtain ⟨hpPos,_,hpInv⟩ := hRec cap hW
  have hScaled : p*(∑ k : Fin A,F k)≤(n:ℝ)^(-9/4:ℝ) := hPaid T v a c A hA cfg
  have hMain : (∑ k : Fin A,F k)≤(n:ℝ)^(-7/4:ℝ) := by
    calc
      _=p⁻¹*(p*(∑ k : Fin A,F k)) := by rw [←mul_assoc,inv_mul_cancel₀ hpPos.ne',one_mul]
      _≤p⁻¹*(n:ℝ)^(-9/4:ℝ) := mul_le_mul_of_nonneg_left hScaled (by positivity)
      _≤(n:ℝ)^(1/2:ℝ)*(n:ℝ)^(-9/4:ℝ) :=
        mul_le_mul_of_nonneg_right hpInv (by positivity)
      _=_ := by rw [←Real.rpow_add hN]; norm_num
  have hEach (k : Fin A) :
      (if 2≤k.val+1 then
          (∑ y : ValidAnchoredInitialLink n (k.val+1) v a c,
            nativeOpenWedgeFullNamedPrefixMass n T (k.val+1) v y.val.val (cfg k y))
        else 0) ≤ F k+(n:ℝ)^k.val*p^(2*k.val)*cost := by
    by_cases hk : 2≤k.val+1
    · simp only [F,ite_eq_left hk]
      apply le_trans (Finset.sum_le_sum (fun y _=>hComp T (k.val+1) v y.val.val (cfg k y) (by have := k.isLt; omega)))
      rw [Finset.sum_add_distrib,add_le_add_iff_left]
      have hCard : Fintype.card (ValidAnchoredInitialLink n (k.val+1) v a c)≤n^k.val := by
        have h := Nat.card_le_card_of_injective
          (fun y : ValidAnchoredInitialLink n (k.val+1) v a c=>y.val) Subtype.val_injective
        have h' := h.trans (anchored_cut_link_card_bound n (k.val+1) a c)
        simpa only [Nat.card_eq_fintype_card,Nat.add_sub_cancel] using h'
      have hSeed (y : ValidAnchoredInitialLink n (k.val+1) v a c) :
          prob Q (bareSeed (host g) (fun h=>decide (traceGood good 0 g h)) ((conePathCore v y.val.val).erase (conePathClosure y.val.val)))≤
          p^(2*k.val) := by
        let seed := (conePathCore v y.val.val).erase (conePathClosure y.val.val)
        have he : conePathClosure y.val.val∈conePathCore v y.val.val := Finset.mem_insert_self _ _
        have hS : seed.card=2*k.val+3 := by
          dsimp [seed]
          rw [Finset.card_erase_of_mem he,conePathCore_card v y.val.val y.property (by omega)]
          omega
        have hSize : seed.card≤cap := by
          rw [hS]
          have hi := k.isLt
          change A≤2*q+1 at hA
          unfold cap nativeSixWidth
          omega
        have h := prefix_induced_spread_padded all g good cap H hN hm' hδn.1 hell hTrack hCanon hSmall seed hSize
        exact h.trans (pow_le_pow_of_le_one hp hp₁ (by rw [hS]; omega))
      refine (Finset.sum_le_sum (fun y _=>mul_le_mul_of_nonneg_right (hSeed y) hCost)).trans ?_
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)) hCost
    · simp only [ite_eq_right hk,F,zero_add]
      positivity
  refine (Finset.sum_le_sum (fun k _=>hEach k)).trans ?_
  rw [Finset.sum_add_distrib,←Finset.sum_mul,Fin.sum_univ_eq_sum_range (fun k => (n:ℝ)^k*p^(2*k))]
  refine add_le_add hMain ?_
  have hBound : (∑ k∈Finset.range A,(n:ℝ)^k*p^(2*k))≤
      ∑ k∈Finset.range (2*q+1),(n:ℝ)^k*p^(2*k) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hA) (fun _ _ _=>by positivity)
  exact (mul_le_mul_of_nonneg_right hBound hCost).trans (hRaw p hp hDen)

end
end JSP960.TrueFourCycle

