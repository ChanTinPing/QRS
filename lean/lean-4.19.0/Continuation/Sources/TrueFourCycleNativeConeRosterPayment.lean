module

public import TrueFourCycleNativeShortCoreRosterTail
public import TrueFourCycleNativeLateLongNamedEffectiveCanonical
public import TrueFourCycleNativeShortConeCovariance
public import TrueFourCycleNativePreStablePassiveCovariance
@[expose] public section

/-! The terminal live-prefix law pays the short/long cone errors over
each anchored roster. Anneal the whole roster using bare positive
core spread. It is not a uniform count over a fixed host, and neither
the private failure nor the retained marker history is conditioned on. -/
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

def nativeConeCellCost (q row L : ℕ) : ℝ :=
  if q<4*L then 4/((L/3).factorial:ℝ)
  else 4*(2*(L:ℝ)+2)*((3*(row:ℝ))^(q/2)/((q/2).factorial:ℝ))

theorem native_cone_cell_cost_nonneg (q row L : ℕ) :
    0≤nativeConeCellCost q row L := by
  unfold nativeConeCellCost
  split <;> positivity

set_option maxHeartbeats 12000000 in
theorem eventually_native_cone_cell_cost_sum (W : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ p : ℝ,0≤p → (n:ℝ)*p^2≤2*lowerCommonD n →
      let q := nativeTerminalDepth n
      let row := sharedUpperRows n
      (∑ L∈Finset.range (2*q+1),((n:ℝ)*p^2)^(L-1)*nativeConeCellCost q row L)≤
          5*(n:ℝ)^(-W) := by
  filter_upwards [eventually_native_long_core_covariance_scalar W,
    eventually_native_short_core_private_raw_scalar W] with n hLong hShort
  intro p hp hDen q row
  let E := (n:ℝ)*p^2
  let S := Finset.range (2*q+1)
  let U (L : ℕ) : ℝ := 4*E^(L-1)/((L/3).factorial:ℝ)
  let V (L : ℕ) : ℝ := (2*(L:ℝ)+2)*E^(L-1)
  let B := (3*(row:ℝ))^(q/2)/((q/2).factorial:ℝ)
  have hEq (L : ℕ) : E^(L-1)*nativeConeCellCost q row L =
      (if q<4*L then U L else 0)+(if 4*L≤q then 4*(V L*B) else 0) := by
    by_cases h : q<4*L
    · simp [nativeConeCellCost,h,not_le.mpr h,U]; ring
    · simp [nativeConeCellCost,h,le_of_not_gt h,V,B]; ring
  change (∑ L∈S,E^(L-1)*nativeConeCellCost q row L)≤_
  simp_rw [hEq,Finset.sum_add_distrib,←Finset.sum_filter]
  have hL : (∑ L∈S.filter (fun L=>q<4*L),U L)≤(n:ℝ)^(-W) := hLong p hp hDen
  have hS : ((∑ L∈S.filter (fun L=>4*L≤q),V L)*B)≤(n:ℝ)^(-W) := hShort p hp hDen
  have hV := mul_le_mul_of_nonneg_left hS (show (0:ℝ)≤4 by norm_num)
  simp only [Finset.sum_mul,Finset.mul_sum] at hV
  linarith only [hL,hV]

/- An arbitrary local error is allowed. The hypotheses mean exactly
that its support has the core, the true strong prefix gate holds, and
its pointwise cost is established there. No postselecting on an active
pivot or on an observed deep path. -/
set_option maxHeartbeats 20000000 in
theorem eventually_native_anchored_cone_error_annealed (W : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ (v a c : ℕ)
      (error : (L : ℕ)→ValidAnchoredInitialLink n L v a c→PrefixTrace (lowerCommonSteps n)→ℝ),
      let all := physicalCompleteOffers n
      let g := physicalCompleteGraph n
      let H := lowerCommonSteps n
      let Q := prefixLaw all H g
      let good := nativeC4Strong n
      let q := nativeTerminalDepth n
      let row := sharedUpperRows n
      (∀ L,3≤L→L≤2*q→∀ y h,
        |error L y h| ≤ (if bareSeed (host g) (fun z=>decide (traceGood good 0 g z))
            (conePathCore v y.val.val) h then nativeConeCellCost q row L else 0)) →
      (∑ L∈Finset.range (2*q+1),if 3≤L then
        (∑ y : ValidAnchoredInitialLink n L v a c,∑ h∈Q.outcomes,Q.weight h*|error L y h|)
        else 0)≤5*(n:ℝ)^(-W) := by
  classical
  let δ (n : ℕ) : ℝ := (n:ℝ)^(-nativeC4CutA)
  have ha : 0<nativeC4CutA := native_c4_cut_a_pos
  have hδ := canonical_row_delta_eventual ha
  have hP := eventual_const_rpow_absorption (c:=8) (a:=2*sharedCutEta) (b:=1) (by norm_num [sharedCutEta])
  filter_upwards [hδ,eventually_shared_c4_padded_corridor δ (show 0<nativeC4CutA/4 by positivity) hδ,
    eventually_native_six_width,native_terminal_integer_bounds,eventually_native_c4_base_data,
    eventually_ge_atTop (12:ℕ),hP,eventually_native_cone_cell_cost_sum W]
    with n hδn hCorr hWidth hInt hBase hn hP hSum
  intro v a c error all g H Q good q row hErr
  let cap := nativeSixWidth n
  let D := lowerCommonD n
  let p := paddedPrefixDensity cap H n (lowerCommonM₀ n) (δ n) (lowerCommonEll n)
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  obtain ⟨hm,_,_⟩ := integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le
    (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hn
  have hm' : 0<lowerCommonM₀ n-3*(H:ℝ) := (Real.rpow_pos_of_pos hN _).trans_le hm
  have hM : 0<lowerCommonM₀ n := by linarith only [hm',Nat.cast_nonneg (α:=ℝ) H]
  have hell : 0≤lowerCommonEll n := by unfold lowerCommonEll; positivity
  have hTrack := shared_c4_induced_tracker_all_caps cap all g (nativeC4Base n) hBase hm'
  have hCanon : ∀ e∈g.toFinset,e.1<e.2 := fun e he =>
    ((completeInitial_mem n e.1 e.2).mp (List.mem_toFinset.mp he)).1
  obtain ⟨hSmall,_,hRel⟩ := hCorr cap hWidth
  have hp : 0≤p := by
    unfold p paddedPrefixDensity
    exact mul_nonneg (div_nonneg hm'.le hM.le) (Real.exp_nonneg _)
  have hDen : (n:ℝ)*p^2≤2*D := hRel.trans
    (mul_le_mul_of_nonneg_right (by norm_num : (11/10:ℝ)≤2) (by linarith : 0≤lowerCommonD n))
  have hp₁ : p≤1 := by
    have hG : 2*D≤(n:ℝ) := by
      rw [Real.rpow_one] at hP
      exact (show 2*D≤_ by linarith only [hInt.2.1]).trans hP
    have hProd : (n:ℝ)*p^2≤(n:ℝ)*1^2 := by rw [one_pow,mul_one]; exact hDen.trans hG
    exact (pow_le_pow_iff_left₀ hp zero_le_one (by decide : 2≠0)).mp (le_of_mul_le_mul_left hProd hN)
  refine (Finset.sum_le_sum (g:=fun L=>((n:ℝ)*p^2)^(L-1)*nativeConeCellCost q row L) ?_).trans (hSum p hp hDen)
  intro L hL
  have hLq : L≤2*q := by have hh := Finset.mem_range.mp hL; omega
  split
  next h3 =>
    have hC : 0≤nativeConeCellCost q row L := native_cone_cell_cost_nonneg q row L
    have hCard : Fintype.card (ValidAnchoredInitialLink n L v a c)≤n^(L-1) := by
      have he := Nat.card_le_card_of_injective
        (fun y : ValidAnchoredInitialLink n L v a c=>y.val) Subtype.val_injective
      simpa only [Nat.card_eq_fintype_card] using he.trans (anchored_cut_link_card_bound n L a c)
    have hOne (y : ValidAnchoredInitialLink n L v a c) :
        (∑ h∈Q.outcomes,Q.weight h*|error L y h|)≤p^(2*(L-1))*nativeConeCellCost q row L := by
      let seed := conePathCore v y.val.val
      let event : PrefixTrace H→Bool :=
        bareSeed (host g) (fun z : PrefixTrace H=>decide (traceGood good 0 g z)) seed
      have hSC := conePathCore_card v y.val.val y.property (show 2≤L by omega)
      have hSize : seed.card≤cap := by
        unfold seed cap nativeSixWidth
        rw [hSC]
        omega
      have hSpread := prefix_induced_spread_padded all g good cap H hN hm' hδn.1 hell hTrack hCanon hSmall seed hSize
      have hExpo : 2*(L-1)≤seed.card := by unfold seed; rw [hSC]; omega
      have hSeed : prob Q event≤p^(2*(L-1)) :=
        hSpread.trans (pow_le_pow_of_le_one hp hp₁ hExpo)
      calc
        _≤∑ h∈Q.outcomes,Q.weight h*(if event h then nativeConeCellCost q row L else 0) :=
          Finset.sum_le_sum (fun h hh=>mul_le_mul_of_nonneg_left (hErr L h3 hLq y h) (Q.weight_nonneg h hh))
        _=prob Q event*nativeConeCellCost q row L := by
          unfold prob
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro h _
          cases hEvent : event h <;> simp [hEvent,bit]
        _≤_ := mul_le_mul_of_nonneg_right hSeed hC
    refine (Finset.sum_le_sum (fun y _=>hOne y)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change _ ≤ ((n:ℝ)*p^2)^(L-1)*nativeConeCellCost q row L
    rw [mul_pow,pow_mul p 2,←mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)) hC
  next _ =>
    exact mul_nonneg (by positivity) (native_cone_cell_cost_nonneg q row L)

end
end JSP960.TrueFourCycle
