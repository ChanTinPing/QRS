module

public import TrueFourCycleRestoreGuardedSpread
public import TrueFourCyclePrefixSourceSectorBridge
public import TrueFourCyclePrefixCenterPolynomial
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset JSP960.TerminalDegreeAdaptive JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.JointRankLaw JSP960.BookSingleSurvival.RankPermutation
open JSP960.CodegreeMomentAssembly JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Topology Classical
noncomputable section

def restoreNominalCenter (n : ℕ) : ℝ := nativeDegreeScale n/(n:ℝ)

def restoreOrderedCapacity (n : ℕ) (q : ℝ) : ℝ := 8*nativeC4DensityCapacity n q

def restoreOrderedRaw (n : ℕ) (g : Graph) : ℝ :=
  cycleFold (nativeRimRestoreTerm (n:=n) (physicalCompleteOffers n) g (nativePrefixMeanDensity n g))

theorem restore_same_center_rank_tail :
    ∀ᶠ n : ℕ in atTop,
      prob (restorePrefixLaw n) (fun w=>decide
        (4*nativePrefixCenterRadius n*restoreNominalCenter n ≤
          |nativePrefixMeanDensity n (host (physicalCompleteGraph n) w)-restoreNominalCenter n|))≤
        8*nativePrefixCenterRadius n+4*(n:ℝ)^(-2:ℝ) := by
  filter_upwards [native_prefix_center_polynomial_any_cut] with n hn
  let f (w : PrefixTrace (lowerCommonSteps n)) := decide
    (4*nativePrefixCenterRadius n*restoreNominalCenter n ≤
      |nativePrefixMeanDensity n (host (physicalCompleteGraph n) w)-restoreNominalCenter n|)
  change prob (restorePrefixLaw n) f ≤ _
  rw [←rank_accepted_prefix_probability _ _ _ (completeInitial_nodup n) f]
  exact hn (lowerCommonSteps n)

theorem restore_forecast_capacity_band (n : ℕ) (hn : 4≤n) (q : ℝ)
    (hq : |q-restoreNominalCenter n|≤restoreNominalCenter n/400) :
    0<restoreOrderedCapacity n q ∧
    restoreOrderedCapacity n q ≤ (61/60:ℝ)*restoreOrderedCapacity n (restoreNominalCenter n) := by
  let b := restoreNominalCenter n
  let N := (n:ℝ)
  have hN : (4:ℝ)≤N := by dsimp [N]; exact_mod_cast hn
  have h0 : 0<N := by linarith
  have hb : 0<b := div_pos (Real.sqrt_pos.mpr (by positivity)) h0
  have hBounds := abs_le.mp hq
  have hq0 : 0<q := by linarith only [hBounds.1,hb]
  have hq1 : q≤(401/400:ℝ)*b := by linarith only [hBounds.2]
  have h5 : q^5≤(61/60:ℝ)*b^5 := by
    calc
      q^5 ≤ ((401/400:ℝ)*b)^5 := pow_le_pow_left₀ hq0.le hq1 5
      _ = (401/400:ℝ)^5*b^5 := mul_pow _ _ _
      _ ≤ (61/60:ℝ)*b^5 := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hb.le 5)
  let S := N*(N-1)*(N-2)*(N-3)
  have hS : 0<S :=
    mul_pos (mul_pos (mul_pos h0 (by linarith)) (by linarith)) (by linarith)
  have hExact (x : ℝ) : restoreOrderedCapacity n x = S*x^5 := by
    unfold restoreOrderedCapacity nativeC4DensityCapacity S N
    ring
  rw [hExact,hExact]
  exact ⟨mul_pos hS (pow_pos hq0 _),
    (mul_le_mul_of_nonneg_left h5 hS.le).trans_eq (by ring)⟩

/-- Exact convention: raw is the ordered 8× statistic. The one-chord diamond
    count is ordered once, and the two equivalent chord positions contribute twice.
    The nominal raw target is (8/3) times the *ordered* nominal capacity. -/
theorem restore_prefix_gap_of_raw (n : ℕ) (hn : 4≤n) (g : Graph)
    (hCenter : |nativePrefixMeanDensity n g-restoreNominalCenter n|≤restoreNominalCenter n/400)
    (hRaw : ((8/3:ℝ)-1/60)*restoreOrderedCapacity n (restoreNominalCenter n)≤restoreOrderedRaw n g) :
    (13/5:ℝ) ≤ prefixNaturalRestore n g := by
  obtain ⟨hPos,hCap⟩ := restore_forecast_capacity_band n hn (nativePrefixMeanDensity n g) hCenter
  have hN : 0<restoreOrderedCapacity n (restoreNominalCenter n) :=
    by linarith only [hPos,hCap]
  change (13/5:ℝ) ≤ restoreOrderedRaw n g/restoreOrderedCapacity n (nativePrefixMeanDensity n g)
  refine (le_div_iff₀ hPos).mpr ?_
  have hL := mul_le_mul_of_nonneg_left hCap (by norm_num : (0:ℝ)≤13/5)
  nlinarith only [hL,hRaw,hN]

end
end JSP960.TrueFourCycle
