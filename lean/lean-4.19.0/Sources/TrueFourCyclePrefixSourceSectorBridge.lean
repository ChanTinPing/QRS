module

public import TrueFourCycleNaturalMeanDecomposition
public import TerminalDegreeLateEnergyThinSameMAnyGapLaw
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.CodegreeMomentAssembly
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.PrefixMixture
open scoped BigOperators Topology Classical
noncomputable section

def nativePrefixMeanDensity (n : ℕ) (g : Graph) : ℝ :=
  2*nativeTerminalEdgeMassMean n (physicalCompleteOffers n) g/((n:ℝ)*((n:ℝ)-1))

def prefixNaturalRestore (n : ℕ) (g : Graph) : ℝ :=
  let p := nativePrefixMeanDensity n g
  cycleFold (nativeRimRestoreTerm (n:=n) (physicalCompleteOffers n) g p)/
    (8*nativeC4DensityCapacity n p)

def prefixNaturalBaseline (n : ℕ) (g : Graph) : ℝ :=
  let p := nativePrefixMeanDensity n g
  ((cycleFold (nativeRimIndependentOff (n:=n) (physicalCompleteOffers n) g p)+
    cycleFold (nativeRimAdjacentOff (n:=n) (physicalCompleteOffers n) g p))+
    cycleFold (nativeRimHigherOff (n:=n) (physicalCompleteOffers n) g p))/
    (8*nativeC4DensityCapacity n p)

theorem prefix_C4_ratio_exact_restore_baseline (n : ℕ) (g : Graph) (hg : Canonical g) :
    prefixC4PredictorRatio n g=prefixNaturalRestore n g+prefixNaturalBaseline n g := by
  let p := nativePrefixMeanDensity n g
  let T := physicalCompleteOffers n
  let C := nativeC4DensityCapacity n p
  have H := true_c4_mean_rim_restore_and_exterior n T g p hg
  change nativeTerminalC4Mean n T g p/C =
    cycleFold (nativeRimRestoreTerm (n:=n) T g p)/(8*C)+
    (cycleFold (nativeRimIndependentOff (n:=n) T g p)+cycleFold (nativeRimAdjacentOff (n:=n) T g p)+
      cycleFold (nativeRimHigherOff (n:=n) T g p))/(8*C)
  by_cases hc : C=0
  · simp [hc]
  · field_simp
    linear_combination C*H

theorem actual_accepted_prefix_host_canonical {k : ℕ} (g : Graph) (w : PrefixTrace k)
    (hg : Canonical g) : Canonical (host g w) := by
  induction k generalizing g with
  | zero => exact hg
  | succ k ih =>
    change Canonical (host (JSP960.BookSingleSurvival.PrefixMixture.advance g w.1) w.2)
    apply ih
    cases h : w.1 with
    | none => simpa [JSP960.BookSingleSurvival.PrefixMixture.advance] using hg
    | some t =>
      change Canonical (removeOffer g t)
      intro e he
      exact hg e (mem_of_mem_remove he)

theorem actual_C4_sameM_of_restore_and_combined_off_lower
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (a b : ℝ) (hGap : 2<a+b)
    (ha : Tendsto (fun n=>prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (prefixNaturalRestore n (host (physicalCompleteGraph n) w)<a))) atTop (𝓝 0))
    (hb : Tendsto (fun n=>prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (prefixNaturalBaseline n (host (physicalCompleteGraph n) w)<b))) atTop (𝓝 0)) :
    Tendsto (fun i=>nativeSameMTV (W i)) atTop (𝓝 1) := by
  apply actual_static_sameM_TV_one_of_prefix_law_C4_gap hInf (a+b-2) (by linarith)
  have h := ha.add hb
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
  have hG : Canonical G := actual_accepted_prefix_host_canonical _ _
    (fun e he=>(completeInitial_mem n e.1 e.2).mp he |>.1)
  have hEq := prefix_C4_ratio_exact_restore_baseline n G hG
  change bit (decide (prefixC4PredictorRatio n G<2+(a+b-2)))≤
    bit (decide (prefixNaturalRestore n G<a))+bit (decide (prefixNaturalBaseline n G<b))
  rw [hEq,show 2+(a+b-2)=a+b by ring]
  by_cases h₁ : prefixNaturalRestore n G<a <;> by_cases h₂ : prefixNaturalBaseline n G<b
  · simp [bit,h₁,h₂]; split <;> norm_num
  · simp [bit,h₁,h₂]; split <;> norm_num
  · simp [bit,h₁,h₂]; split <;> norm_num
  · have hnot : ¬prefixNaturalRestore n G+prefixNaturalBaseline n G<a+b := by
      linarith only [le_of_not_gt h₁,le_of_not_gt h₂]
    simp [bit,h₁,h₂,hnot]

#print axioms actual_C4_sameM_of_restore_and_combined_off_lower
end
end JSP960.TrueFourCycle
