module

public import TrueFourCycleHigherOffActualDensityWindow
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalDegreeAdaptive
open Filter Finset
open scoped BigOperators Topology Classical
noncomputable section

def higherOffActualForecastGood (n : ℕ) (G : Graph) : Bool :=
  decide (higherOffConditionalTerminalBad (physicalCompleteOffers n) G
    (higherOffTerminalScoreBad n)≤(n:ℝ)⁻¹)

theorem higher_off_native_actual_forecast_window (n : ℕ) (hn : 2≤n) (G : Graph)
    (hCanon : Canonical G) (hGood : higherOffActualForecastGood n G=true) :
    (1/2:ℝ)*(n:ℝ)^(-1/2:ℝ)≤nativePrefixMeanDensity n G ∧
      nativePrefixMeanDensity n G≤8*(n:ℝ)^(-1/2:ℝ) := by
  let T := physicalCompleteOffers n
  let D := suffixLaw T G
  let X := fun w=>nativeTerminalEdgeMassScore n (suffixTerminal T G w)
  let good := fun w=> !(higherOffTerminalScoreBad n (suffixTerminal T G w))
  have hn2 : (2:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith
  have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hn0
  have hs1 : 1≤Real.sqrt (n:ℝ) := (Real.le_sqrt (by norm_num) hn0.le).mpr (by linarith)
  have hm : nativeTerminalEdgeMassMean n T G=mean D X := exact_suffix_edge_mass_functional n T G id
  have hBand : higherOffWindowLow n*(1-(n:ℝ)⁻¹) ≤ mean D X ∧
      mean D X ≤ higherOffWindowHigh n+(n:ℝ)⁻¹*(n:ℝ)^2 := by
    apply higher_off_forecast_band_of_bad_mass D good X
    · unfold higherOffWindowLow; positivity
    · unfold higherOffWindowHigh; positivity
    · positivity
    · intro w _
      have hCanon' : Canonical (suffixTerminal T G w) :=
        fun e he=>hCanon e (mem_of_mem_scan _ _ he)
      have hCard := (degreePhysicalGraph n (suffixTerminal T G w)).card_edgeFinset_le_card_choose_two
      have hh : (c4PhaseHost n (suffixTerminal T G w)).card≤n^2 := by
        rw [phase_host_is_degree_graph_edges n _ hCanon']
        exact (by simpa using hCard : _≤n.choose 2) |>.trans (Nat.choose_le_pow n 2)
      exact ⟨by unfold X nativeTerminalEdgeMassScore; positivity,by
        unfold X nativeTerminalEdgeMassScore
        exact_mod_cast hh⟩
    · intro w _ hw
      have hB : higherOffTerminalScoreBad n (suffixTerminal T G w)=false := by simpa [good] using hw
      have hN := of_decide_eq_false hB
      exact ⟨le_of_not_gt (fun h=>hN (Or.inl h)),le_of_not_gt (fun h=>hN (Or.inr h))⟩
    · have hB := of_decide_eq_true hGood
      simpa only [good,Bool.not_not] using hB
  have hq : nativePrefixMeanDensity n G = 2*mean D X/((n:ℝ)*((n:ℝ)-1)) := by
    unfold nativePrefixMeanDensity
    rw [hm]
  rw [hq,show (-1/2:ℝ)=-(1/2) by ring,Real.rpow_neg hn0.le,←Real.sqrt_eq_rpow]
  have hc : 0<(n:ℝ)*((n:ℝ)-1) := mul_pos hn0 (by linarith only [hn2])
  have hnS := Real.sq_sqrt hn0.le
  have hL : (7/20:ℝ)*((n:ℝ)-1)*Real.sqrt n≤mean D X := by
    convert hBand.1 using 1
    unfold higherOffWindowLow
    field_simp
    ring
  have hU : mean D X≤(2:ℝ)*(n:ℝ)*Real.sqrt n := by
    apply hBand.2.trans
    unfold higherOffWindowHigh
    have hN : (n:ℝ)⁻¹*(n:ℝ)^2=n := by
      field_simp [hn0.ne']; ring
    rw [hN]
    nlinarith only [mul_le_mul_of_nonneg_left hs1 hn0.le]
  constructor
  · apply (le_div_iff₀ hc).mpr
    apply (mul_le_mul_right hs).mp
    calc
      _ = (1/2:ℝ)*((n:ℝ)*((n:ℝ)-1)) := by field_simp [hs.ne']; ring
      _ ≤ (7/10:ℝ)*((n:ℝ)*((n:ℝ)-1)) :=
        mul_le_mul_of_nonneg_right (by norm_num) hc.le
      _ = (2*((7/20:ℝ)*((n:ℝ)-1)*Real.sqrt n))*Real.sqrt n := by
        rw [show (2*((7/20:ℝ)*((n:ℝ)-1)*Real.sqrt n))*Real.sqrt n =
          (7/10:ℝ)*((Real.sqrt n)^2*((n:ℝ)-1)) by ring,hnS]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hL (by norm_num)) hs.le
  · apply (div_le_iff₀ hc).mpr
    apply (mul_le_mul_right hs).mp
    calc
      _ ≤ (2*((2:ℝ)*(n:ℝ)*Real.sqrt n))*Real.sqrt n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU (by norm_num)) hs.le
      _ = (4:ℝ)*(n:ℝ)*(n:ℝ) := by
        rw [show (2*((2:ℝ)*(n:ℝ)*Real.sqrt n))*Real.sqrt n =
          (4:ℝ)*(n:ℝ)*(Real.sqrt n)^2 by ring,hnS]
      _ ≤ (8:ℝ)*((n:ℝ)*((n:ℝ)-1)) := by
        have h := mul_le_mul_of_nonneg_left (show (n:ℝ)≤2*((n:ℝ)-1) by linarith only [hn2])
          (show 0≤(4:ℝ)*(n:ℝ) by positivity)
        nlinarith only [h]
      _ = _ := by field_simp [hs.ne']

theorem eventually_higher_off_forecast_gate_tail (k : ℝ) (hk : 0≤k) :
    ∀ᶠ n : ℕ in atTop,
      prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
        (fun h=> !higherOffActualForecastGood n (host (physicalCompleteGraph n) h))≤
        2*(n:ℝ)^(-(k-1)) := by
  filter_upwards [eventually_higher_off_conditional_score_bad_prefix k hk] with n h
  apply le_trans _ h
  apply prob_mono_on
  intro w _ hw
  unfold higherOffActualForecastGood at hw
  simpa using hw

theorem eventually_higher_off_native_density_and_capacity :
    ∀ᶠ n : ℕ in atTop,∀ G : Graph,Canonical G→higherOffActualForecastGood n G=true →
      0≤nativePrefixMeanDensity n G ∧
      nativePrefixMeanDensity n G≤(n:ℝ)^(-49/100:ℝ) ∧
      (1/256:ℝ)*(n:ℝ)^(3/2:ℝ)≤8*nativeC4DensityCapacity n (nativePrefixMeanDensity n G) := by
  have ha := eventual_const_rpow_absorption (c:=8) (a:=(-1/2:ℝ)) (b:=(-49/100:ℝ)) (by norm_num)
  filter_upwards [ha,eventually_ge_atTop (6:ℕ)] with n hAbs hn
  intro G hG hGood
  obtain ⟨hL,hU⟩ := higher_off_native_actual_forecast_window n (by omega) G hG hGood
  exact ⟨(by positivity : 0≤(1/2:ℝ)*(n:ℝ)^(-1/2:ℝ)).trans hL,hU.trans hAbs,
    higher_off_density_capacity_from_lower_window hn _ hL⟩

#print axioms eventually_higher_off_native_density_and_capacity
#print axioms higher_off_native_actual_forecast_window
#print axioms eventually_higher_off_forecast_gate_tail
end
end JSP960.TrueFourCycle
