module

-- Source-only: exact same-forecast open + occupied split for all true adjacent OFF slots.
public import TrueFourCycleAdjacentOccupiedRotation
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly Finset
open Filter
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped BigOperators Topology Classical
noncomputable section

def nativeAdjacentOpenAllRim (n : ℕ) (g : Graph) (a b c d : Fin n) : ℝ :=
  if distinctCycle a b c d ∧ edge a.val c.val∉g ∧ edge b.val d.val∉g then
    nativeRimAdjacentOff (physicalCompleteOffers n) g (nativePrefixMeanDensity n g) a b c d
  else 0

def prefixAdjacentOpenNormalized (n : ℕ) (g : Graph) : ℝ :=
  (cycleFold (nativeAdjacentOpenAllRim n g))/
    (8*nativeC4DensityCapacity n (nativePrefixMeanDensity n g))

def prefixAdjacentAllOccupiedNormalized (n : ℕ) (g : Graph) : ℝ :=
  (cycleFold (nativeAdjacentOccupiedAllRim n g))/
    (8*nativeC4DensityCapacity n (nativePrefixMeanDensity n g))

def prefixAdjacentTrueNormalized (n : ℕ) (g : Graph) : ℝ :=
  cycleFold (nativeRimAdjacentOff (n:=n) (physicalCompleteOffers n) g (nativePrefixMeanDensity n g))/
    (8*nativeC4DensityCapacity n (nativePrefixMeanDensity n g))

theorem native_adjacent_off_open_occupied_exact (n : ℕ) (g : Graph) :
    prefixAdjacentTrueNormalized n g =
      prefixAdjacentOpenNormalized n g+prefixAdjacentAllOccupiedNormalized n g := by
  unfold prefixAdjacentTrueNormalized prefixAdjacentOpenNormalized prefixAdjacentAllOccupiedNormalized
  rw [←add_div,←cycleFold_add]
  congr 1
  unfold cycleFold
  refine Finset.sum_congr rfl (fun a _=>Finset.sum_congr rfl (fun b _=>
    Finset.sum_congr rfl (fun c _=>Finset.sum_congr rfl (fun d _=>?_))))
  by_cases hD : distinctCycle a b c d
  · by_cases hA : edge a.val c.val∈g <;> by_cases hB : edge b.val d.val∈g <;>
      simp [hD,hA,hB,nativeAdjacentOpenAllRim,nativeAdjacentOccupiedAllRim]
  · simp only [ite_eq_right hD]

/-- The narrower true open-sector convergence is now the only adjacent input;
the separately priced occupied full-rank piece is used without a new guard. -/
theorem native_adjacent_true_tail_of_open
    (hOpen : ∀ δ : ℝ, 0<δ →
      Tendsto (fun n=>prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
        (fun w=>decide (δ≤|prefixAdjacentOpenNormalized n (host (physicalCompleteGraph n) w)|)))
        atTop (𝓝 0))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n=>prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (ε≤|prefixAdjacentTrueNormalized n (host (physicalCompleteGraph n) w)|)))
      atTop (𝓝 0) := by
  have ho := hOpen (ε/2) (by positivity)
  have hd := adjacent_occupied_actual_all_slots_tail (ε/2) (by positivity)
  change Tendsto (fun n=>prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n)
    (physicalCompleteGraph n)) (fun w=>decide (ε/2≤
      |prefixAdjacentAllOccupiedNormalized n (host (physicalCompleteGraph n) w)|)))
    atTop (𝓝 0) at hd
  have hUpper := ho.add hd
  rw [add_zero] at hUpper
  apply squeeze_zero' (Eventually.of_forall (fun n=>by
    unfold prob
    exact Finset.sum_nonneg (fun w hw=>
      mul_nonneg ((prefixLaw _ _ _).weight_nonneg w hw) (by unfold bit; split <;> norm_num))))
      _ hUpper
  apply Eventually.of_forall
  intro n
  unfold prob
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w hw
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ ((prefixLaw _ _ _).weight_nonneg w hw)
  let G := host (physicalCompleteGraph n) w
  let x := prefixAdjacentOpenNormalized n G
  let y := prefixAdjacentAllOccupiedNormalized n G
  change bit (decide (ε≤|prefixAdjacentTrueNormalized n G|))≤
    bit (decide (ε/2≤|x|))+bit (decide (ε/2≤|y|))
  rw [native_adjacent_off_open_occupied_exact]
  change bit (decide (ε≤|x+y|))≤bit (decide (ε/2≤|x|))+bit (decide (ε/2≤|y|))
  by_cases hx : ε/2≤|x| <;> by_cases hy : ε/2≤|y|
  · simp [bit,hx,hy]; split <;> norm_num
  · simp [bit,hx,hy]; split <;> norm_num
  · simp [bit,hx,hy]; split <;> norm_num
  · have ha := abs_add_le x y
    have hn : ¬ε≤|x+y| := by
      linarith only [ha,lt_of_not_ge hx,lt_of_not_ge hy]
    simp [bit,hx,hy,hn]

#print axioms native_adjacent_off_open_occupied_exact
#print axioms native_adjacent_true_tail_of_open
end
end JSP960.TrueFourCycle
