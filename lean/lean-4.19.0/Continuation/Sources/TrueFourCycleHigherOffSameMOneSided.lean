module

public import TrueFourCyclePrefixSourceSectorBridge
public import TrueFourCycleHigherOffActualSeedSparsity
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

def prefixHigherOffNormalized (n : ℕ) (g : Graph) : ℝ :=
  let q := nativePrefixMeanDensity n g
  cycleFold (nativeRimHigherOff (n:=n) (physicalCompleteOffers n) g q) /
    (8*nativeC4DensityCapacity n q)

def prefixOrdinaryAdjacentOffNormalized (n : ℕ) (g : Graph) : ℝ :=
  let q := nativePrefixMeanDensity n g
  (cycleFold (nativeRimIndependentOff (n:=n) (physicalCompleteOffers n) g q)+
   cycleFold (nativeRimAdjacentOff (n:=n) (physicalCompleteOffers n) g q)) /
    (8*nativeC4DensityCapacity n q)

set_option maxHeartbeats 1200000 in
theorem higher_off_same_density_split (n : ℕ) (g : Graph) :
    prefixNaturalBaseline n g=prefixOrdinaryAdjacentOffNormalized n g+
      prefixHigherOffNormalized n g := by
  unfold prefixNaturalBaseline prefixOrdinaryAdjacentOffNormalized prefixHigherOffNormalized
  exact add_div _ _ _

set_option maxHeartbeats 1200000 in
/-- This is deliberately the lower-separation endpoint, not an
assertion that the true signed coefficient equals 8/3. -/
theorem higher_off_actual_sameM_one_sided
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (a b c : ℝ) (hGap : 2<a+(b+c))
    (hA : Tendsto (fun n=>prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (prefixNaturalRestore n (host (physicalCompleteGraph n) w)<a))) atTop (𝓝 0))
    (hB : Tendsto (fun n=>prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (prefixOrdinaryAdjacentOffNormalized n (host (physicalCompleteGraph n) w)<b))) atTop (𝓝 0))
    (hC : Tendsto (fun n=>prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (prefixHigherOffNormalized n (host (physicalCompleteGraph n) w)<c))) atTop (𝓝 0)) :
    Tendsto (fun i=>nativeSameMTV (W i)) atTop (𝓝 1) := by
  apply actual_C4_sameM_of_restore_and_combined_off_lower hInf a (b+c) hGap hA
  have h := hB.add hC
  rw [add_zero] at h
  apply squeeze_zero' (Eventually.of_forall (fun n=>by
    apply sum_nonneg; intro w hw
    exact mul_nonneg ((prefixLaw _ _ _).weight_nonneg w hw) (by unfold bit; split <;> norm_num))) _ h
  apply Eventually.of_forall
  intro n
  unfold prob
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro w hw
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ ((prefixLaw _ _ _).weight_nonneg w hw)
  let G := host (physicalCompleteGraph n) w
  change bit (decide (prefixNaturalBaseline n G<b+c))≤
    bit (decide (prefixOrdinaryAdjacentOffNormalized n G<b))+
    bit (decide (prefixHigherOffNormalized n G<c))
  rw [higher_off_same_density_split]
  by_cases h₁ : prefixOrdinaryAdjacentOffNormalized n G<b <;>
    by_cases h₂ : prefixHigherOffNormalized n G<c
  · simp [bit,h₁,h₂]; split <;> norm_num
  · simp [bit,h₁,h₂]; split <;> norm_num
  · simp [bit,h₁,h₂]; split <;> norm_num
  · have hnot : ¬prefixOrdinaryAdjacentOffNormalized n G+prefixHigherOffNormalized n G<b+c := by
      linarith only [le_of_not_gt h₁,le_of_not_gt h₂]
    simp [bit,h₁,h₂,hnot]

#print axioms higher_off_actual_sameM_one_sided
end
end JSP960.TrueFourCycle
