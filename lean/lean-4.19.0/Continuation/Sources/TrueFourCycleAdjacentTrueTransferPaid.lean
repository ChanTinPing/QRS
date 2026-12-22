module

-- Source-only: absolute annealed payment for the true→literal effective covariance patch.
public import TrueFourCycleAdjacentTrueRowGuard
public import TrueFourCycleHigherOffActualForecastGuard
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open Filter
open scoped BigOperators Topology Classical
noncomputable section
local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _

def nativeAdjacentGenuineTransferDebt (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let G := host (physicalCompleteGraph n) h
  let L := nativeAdjacentTruePassive (n:=n) G
  |nativeAdjacentSignedContraction G (fun w=>nativeAdjacentTrueByKey w h) L-
    nativeAdjacentSignedContraction G (fun w=>nativeAdjacentEffectiveByKey w h) L|

theorem eventually_native_adjacent_genuine_transfer_paid :
    ∀ᶠ n : ℕ in atTop,
      mean (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
        (fun h=>if higherOffNativeKeep n h then nativeAdjacentGenuineTransferDebt n h else 0)
        ≤120*(n:ℝ)^(127/100:ℝ) := by
  filter_upwards [eventually_native_adjacent_roster_annealed,eventually_canonical_native_C4_handoff,
    eventually_higher_off_native_density_and_capacity,eventually_ge_atTop (1:ℕ)]
    with n hPrice hPhys hForecast hn
  let G₀ := physicalCompleteGraph n
  let T := physicalCompleteOffers n
  let H := lowerCommonSteps n
  let Q := prefixLaw T H G₀
  let D (h : PrefixTrace H) :=
    ∑ w : AdjacentWedgeKey n,|nativeAdjacentTrueByKey w h-nativeAdjacentEffectiveByKey w h|
  let R := 4*(n:ℝ)^(1/50:ℝ)
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := by linarith
  have hR : 0≤R := by unfold R; positivity
  have hPoint (h : PrefixTrace H) :
      (if higherOffNativeKeep n h then nativeAdjacentGenuineTransferDebt n h else 0)≤R*D h := by
    by_cases hK : higherOffNativeKeep n h=true
    · rw [ite_eq_left hK]
      obtain ⟨hTrace,hF⟩ := Bool.and_eq_true_iff.mp hK
      have hStep : nativeC4Strong n H (host G₀ h) := by
        have hh : traceGood (nativeC4Strong n) 0 G₀ h := of_decide_eq_true hTrace
        simpa only [zero_add] using native_c4_trace_endpoint (nativeC4Strong n) h hh
      obtain ⟨hEnd,hGeom⟩ := hPhys _ hStep.1.1.1 hStep.1.2
        (native_c4_wheels_restrict hStep.1.1.2)
      have hG : Canonical (host G₀ h) := hEnd.canonical
      have hh := hForecast _ hG hF
      exact native_open_covariance_swap_absolute (host G₀ h) (fun w=>nativeAdjacentTrueByKey w h)
        (fun w=>nativeAdjacentEffectiveByKey w h) (nativeAdjacentTruePassive (n:=n) (host G₀ h)) R
        (fun w=>native_adjacent_true_passive_row_bound hn _ hG hGeom ⟨hh.1,hh.2.1⟩
          w.a w.c w.property.2.2)
    · rw [ite_eq_right hK]
      exact mul_nonneg hR (Finset.sum_nonneg (fun w _=>abs_nonneg _))
  change mean Q (fun h=>if higherOffNativeKeep n h then nativeAdjacentGenuineTransferDebt n h else 0)≤_
  calc
    _ ≤ R*mean Q D := by
      unfold mean
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun h hh=>by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hPoint h) (Q.weight_nonneg h hh))
    _ ≤ R*(24*(n:ℝ)^(5/4:ℝ)+6*(n:ℝ)) := mul_le_mul_of_nonneg_left hPrice hR
    _ = 96*(n:ℝ)^(127/100:ℝ)+24*(n:ℝ)^(51/50:ℝ) := by
      have hA : (n:ℝ)^(1/50:ℝ)*(n:ℝ)^(5/4:ℝ)=(n:ℝ)^(127/100:ℝ) := by
        rw [←Real.rpow_add hn0]; norm_num
      have hB : (n:ℝ)^(1/50:ℝ)*(n:ℝ)=(n:ℝ)^(51/50:ℝ) := by
        calc
          _=(n:ℝ)^(1/50:ℝ)*(n:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
          _=_ := by rw [←Real.rpow_add hn0]; norm_num
      unfold R
      rw [show (4*(n:ℝ)^(1/50:ℝ))*(24*(n:ℝ)^(5/4:ℝ)+6*(n:ℝ))=
        96*((n:ℝ)^(1/50:ℝ)*(n:ℝ)^(5/4:ℝ))+24*((n:ℝ)^(1/50:ℝ)*(n:ℝ)) by ring,
        hA,hB]
    _ ≤ _ := by
      have hX : (n:ℝ)^(51/50:ℝ)≤(n:ℝ)^(127/100:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
      linarith only [hX]

#print axioms eventually_native_adjacent_genuine_transfer_paid
end
end JSP960.TrueFourCycle
