module

public import TrueFourCyclePrefixSourceSectorBridge
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity
open Filter Finset JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open scoped BigOperators Topology Classical
noncomputable section

def prefixNaturalIndependentOff (n : ℕ) (g : Graph) : ℝ :=
  let p := nativePrefixMeanDensity n g
  cycleFold (nativeRimIndependentOff (n:=n) (physicalCompleteOffers n) g p)/
    (8*nativeC4DensityCapacity n p)

def prefixNaturalAdjacentOff (n : ℕ) (g : Graph) : ℝ :=
  let p := nativePrefixMeanDensity n g
  cycleFold (nativeRimAdjacentOff (n:=n) (physicalCompleteOffers n) g p)/
    (8*nativeC4DensityCapacity n p)

def prefixNaturalHighOrOppositeOff (n : ℕ) (g : Graph) : ℝ :=
  let p := nativePrefixMeanDensity n g
  cycleFold (nativeRimHigherOff (n:=n) (physicalCompleteOffers n) g p)/
    (8*nativeC4DensityCapacity n p)

def nativeRimIndependentOn {n : ℕ} (T : Finset Offer) (g : Graph) (p : ℝ)
    (a b c d : Fin n) : ℝ :=
  ∏ j,(suffixMarginal (suffixLaw T g) (terminalRimReadout T g (nativeRimEdges a b c d)) j-p)

def prefixNaturalIndependentOn (n : ℕ) (g : Graph) : ℝ :=
  let p := nativePrefixMeanDensity n g
  cycleFold (nativeRimIndependentOn (n:=n) (physicalCompleteOffers n) g p)/
    (8*nativeC4DensityCapacity n p)

def prefixNaturalIndependentIntervention (n : ℕ) (g : Graph) : ℝ :=
  prefixNaturalIndependentOn n g-prefixNaturalIndependentOff n g

theorem prefix_natural_baseline_three_sectors (n : ℕ) (g : Graph) :
    prefixNaturalBaseline n g=prefixNaturalIndependentOff n g+prefixNaturalAdjacentOff n g+
      prefixNaturalHighOrOppositeOff n g := by
  unfold prefixNaturalBaseline prefixNaturalIndependentOff prefixNaturalAdjacentOff
    prefixNaturalHighOrOppositeOff
  dsimp only
  simp only [add_div]

/-- All four sectors at exactly the Lean prefix predictor center and
the unordered-cycle normalization. Singles vanish identically; the
six two-index terms are partitioned into four adjacent and two opposite. -/
theorem prefix_natural_four_normalized_sectors (n : ℕ) (g : Graph) (hg : Canonical g) :
    prefixC4PredictorRatio n g=prefixNaturalRestore n g+prefixNaturalIndependentOff n g+
      prefixNaturalAdjacentOff n g+prefixNaturalHighOrOppositeOff n g := by
  rw [prefix_C4_ratio_exact_restore_baseline n g hg,prefix_natural_baseline_three_sectors]
  ring

/-- The new real marginal perturbation is a replacement, not an
additional source. With the natural independent product the joint
restore term must subtract the independent ON-minus-OFF debt. -/
theorem prefix_natural_four_sectors_with_independent_on (n : ℕ) (g : Graph) (hg : Canonical g) :
    prefixC4PredictorRatio n g=
      (prefixNaturalRestore n g-prefixNaturalIndependentIntervention n g)+
        prefixNaturalIndependentOn n g+prefixNaturalAdjacentOff n g+
          prefixNaturalHighOrOppositeOff n g := by
  rw [prefix_natural_four_normalized_sectors n g hg]
  unfold prefixNaturalIndependentIntervention
  ring

/-- The only lower-bound combination needed by the same-M proof:
aggregate signed sectors first, then demand a fixed gap. This makes
no sign assertion about any individual sector and uses the same
original accepted handoff as ThinSameMAnyGapLaw. -/
theorem actual_C4_sameM_of_four_sector_sum_lower
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (δ : ℝ) (hδ : 0<δ)
    (hMean : Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>let G := host (physicalCompleteGraph n) w
        decide (prefixNaturalRestore n G+prefixNaturalIndependentOff n G+
          prefixNaturalAdjacentOff n G+prefixNaturalHighOrOppositeOff n G<2+δ)))
      atTop (𝓝 0)) : Tendsto (fun i=>nativeSameMTV (W i)) atTop (𝓝 1) := by
  apply actual_static_sameM_TV_one_of_prefix_law_C4_gap hInf δ hδ
  apply hMean.congr
  intro n
  apply congrArg (prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n)
    (physicalCompleteGraph n)))
  funext w
  let G := host (physicalCompleteGraph n) w
  have hG : Canonical G := actual_accepted_prefix_host_canonical _ _
    (fun e he=>(completeInitial_mem n e.1 e.2).mp he |>.1)
  change decide (prefixNaturalRestore n G+prefixNaturalIndependentOff n G+prefixNaturalAdjacentOff n G+
    prefixNaturalHighOrOppositeOff n G<2+δ)=decide (prefixC4PredictorRatio n G<2+δ)
  rw [prefix_natural_four_normalized_sectors _ _ hG]

end
end JSP960.TrueFourCycle
