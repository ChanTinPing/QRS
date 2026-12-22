module

-- Uncompiled two-sided threshold: the one specified occupied adjacent slot, at the canonical forecast.
public import TrueFourCycleAdjacentOccupiedAllBins
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open Filter Finset
open scoped BigOperators Topology Classical
noncomputable section

def prefixAdjacentOccupiedNormalized (n : ℕ) (g : Graph) : ℝ :=
  prefixAdjacentOccupiedNumerator n g/(8*nativeC4DensityCapacity n (nativePrefixMeanDensity n g))

theorem adjacent_occupied_accepted_prefix_rate_from_cells
    (good : ∀ n,PrefixTrace (lowerCommonSteps n)→Bool) {c K : ℝ}
    (hc : 0<c) (_hK : 0≤K)
    (hGood : Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=> !good n w)) atTop (𝓝 0))
    (hPaid : ∀ᶠ n : ℕ in atTop,
      mean (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
        (fun w=>if good n w then
          |prefixAdjacentOccupiedNumerator n (host (physicalCompleteGraph n) w)| else 0) ≤
        K*(n:ℝ)^(121/100:ℝ))
    (hCap : ∀ᶠ n : ℕ in atTop,∀ w,good n w=true →
      c*(n:ℝ)^(3/2:ℝ) ≤ 8*nativeC4DensityCapacity n
        (nativePrefixMeanDensity n (host (physicalCompleteGraph n) w)))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (ε≤|prefixAdjacentOccupiedNormalized n (host (physicalCompleteGraph n) w)|)))
      atTop (𝓝 0) := by
  have hTail : Tendsto (fun n : ℕ=>
      (K/(ε*c))*(n:ℝ)^(-(29/100):ℝ)) atTop (𝓝 0) := by
    have h0 := ((tendsto_rpow_neg_atTop (show 0<(29/100:ℝ) by norm_num)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)).const_mul (K/(ε*c))
    simpa using h0
  have hUpper := hGood.add hTail
  rw [add_zero] at hUpper
  apply squeeze_zero' (Eventually.of_forall (fun n=>by
    apply sum_nonneg; intro w hw
    exact mul_nonneg ((prefixLaw _ _ _).weight_nonneg w hw) (by unfold bit; split <;> norm_num))) _ hUpper
  filter_upwards [hPaid,hCap,eventually_ge_atTop (1:ℕ)] with n hPaid hCap hn
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  let D := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
  let F := fun (w : PrefixTrace (lowerCommonSteps n))=>prefixAdjacentOccupiedNumerator n (host (physicalCompleteGraph n) w)
  let cap := fun (w : PrefixTrace (lowerCommonSteps n))=>8*nativeC4DensityCapacity n (nativePrefixMeanDensity n (host (physicalCompleteGraph n) w))
  let t := ε*c*(n:ℝ)^(3/2:ℝ)
  have ht : 0<t := by dsimp [t]; positivity
  have hMark := weighted_tail_guarded_absolute D (good n)
    (fun w=>ε≤|prefixAdjacentOccupiedNormalized n (host (physicalCompleteGraph n) w)|) F t ht
    (by
      intro w _ hgw hw
      have hCp : 0<cap w := lt_of_lt_of_le (by positivity : 0<c*(n:ℝ)^(3/2:ℝ)) (hCap w hgw)
      change ε≤|F w / cap w| at hw
      rw [abs_div,abs_of_pos hCp] at hw
      have hL := (le_div_iff₀ hCp).mp hw
      have hh := mul_le_mul_of_nonneg_left (hCap w hgw) hε.le
      change ε*c*(n:ℝ)^(3/2:ℝ)≤|F w|
      exact (le_of_eq (mul_assoc ε c ((n:ℝ)^(3/2:ℝ)))).trans (hh.trans hL))
  apply hMark.trans
  apply add_le_add_right
  calc
    _ ≤ (K*(n:ℝ)^(121/100:ℝ))/t := div_le_div_of_nonneg_right hPaid ht.le
    _ = _ := by
      dsimp [t]
      rw [show (- (29/100):ℝ)=121/100-3/2 by norm_num, Real.rpow_sub hn']
      ring

theorem adjacent_occupied_actual_normalized_tail (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (ε≤|prefixAdjacentOccupiedNormalized n (host (physicalCompleteGraph n) w)|)))
      atTop (𝓝 0) := by
  apply adjacent_occupied_accepted_prefix_rate_from_cells higherOffNativeKeep
    (c:=(1/256:ℝ)) (K:=2048) (by norm_num) (by norm_num)
    higher_off_actual_native_keep_negligible
    (eventually_adjacent_occupied_native_numerator_from_pad eventually_higher_off_native_pad)
    _ ε hε
  filter_upwards [eventually_higher_off_native_density_and_capacity] with n hD
  intro w hw
  have hCanon : Canonical (host (physicalCompleteGraph n) w) := by
    apply actual_accepted_prefix_host_canonical
    intro e he
    exact (completeInitial_mem n e.1 e.2).mp he |>.1
  simp only [higherOffNativeKeep,Bool.and_eq_true,decide_eq_true_eq] at hw
  exact (hD _ hCanon hw.2).2.2

#print axioms adjacent_occupied_actual_normalized_tail
end
end JSP960.TrueFourCycle
