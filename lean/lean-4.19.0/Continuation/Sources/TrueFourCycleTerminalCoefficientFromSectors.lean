module

public import TerminalDegreeLateEnergyThinSameMMeanTwoSided
public import TrueFourCycleNormalizedSectorLedger
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookPrivateCavity JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.PrefixMixture
open scoped BigOperators Topology Classical
noncomputable section

/-- The four exact terms of the signed conditional mean at the actual handoff. -/
def prefixC4Sector (n : ℕ) (g : Graph) (j : Fin 4) : ℝ :=
  ![prefixNaturalRestore n g,prefixNaturalIndependentOff n g,
    prefixNaturalAdjacentOff n g,prefixNaturalHighOrOppositeOff n g] j

def prefixC4SectorTarget (j : Fin 4) : ℝ :=
  if j=0 then 8/3 else 0

theorem prefix_C4_four_sector_error (n : ℕ) (g : Graph) (hG : Canonical g) :
    prefixC4PredictorRatio n g-8/3 =
      ∑ j : Fin 4, (prefixC4Sector n g j-prefixC4SectorTarget j) := by
  rw [prefix_natural_four_normalized_sectors n g hG,Finset.sum_sub_distrib]
  simp [prefixC4Sector,prefixC4SectorTarget,Fin.sum_univ_succ]; ring

theorem prefix_C4_predictor_error_rank_law (n : ℕ) (η : ℝ) :
    prob (t4RankN n) (fun r=>decide (η≤|nativeC4PrefixSuffixMeanRatio n r-8/3|)) =
    prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (η≤|prefixC4PredictorRatio n (host (physicalCompleteGraph n) w)-8/3|)) := by
  let T := physicalCompleteOffers n
  let H := lowerCommonSteps n
  let g := physicalCompleteGraph n
  let P (w : PrefixTrace H) := decide (η≤|prefixC4PredictorRatio n (host g w)-8/3|)
  exact rank_accepted_prefix_probability T H g (completeInitial_nodup n) P

/-- Combine two-sided normalized capacities under the same original accepted-prefix law. -/
theorem actual_rank_C4_error_tail_of_four_sector_limits
    (hSector : ∀ (j : Fin 4) (η : ℝ), 0<η → Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (η≤|prefixC4Sector n (host (physicalCompleteGraph n) w) j-
        prefixC4SectorTarget j|))) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0<ε → Tendsto (fun n=>prob (t4RankN n) (fun r=>
      decide (ε≤nativeRankC4Error n r))) atTop (𝓝 0) := by
  apply native_rank_C4_error_tail_of_prefix_mean
  intro η hη
  let P (n : ℕ) :=
    prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
  let F (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) (j : Fin 4) :=
    prefixC4Sector n (host (physicalCompleteGraph n) w) j-prefixC4SectorTarget j
  let Q (n : ℕ) (j : Fin 4) := prob (P n) (fun w=>decide (η/4≤|F n w j|))
  have h (j : Fin 4) : Tendsto (fun n=>Q n j) atTop (𝓝 0) := hSector j (η/4) (by positivity)
  have hQ : Tendsto (fun n=>∑ j : Fin 4,Q n j) atTop (𝓝 0) := by
    have hSum := ((h 0).add (h 1)).add ((h 2).add (h 3))
    simp only [add_zero] at hSum
    apply hSum.congr
    intro n
    simp [Fin.sum_univ_succ]; ring
  apply squeeze_zero' (Eventually.of_forall (fun n=>by
    apply sum_nonneg
    intro r hr
    exact mul_nonneg ((t4RankN n).weight_nonneg r hr) (by unfold bit; split <;> norm_num))) _ hQ
  apply Eventually.of_forall
  intro n
  rw [prefix_C4_predictor_error_rank_law]
  change prob (P n) _≤∑ j : Fin 4,Q n j
  apply prob_cover
  intro w _ hw
  simp only [Finset.mem_univ, true_and, decide_eq_true_eq]
  have hBad := of_decide_eq_true hw
  let G := host (physicalCompleteGraph n) w
  have hG : Canonical G := actual_accepted_prefix_host_canonical _ _
    (fun e he=>(physicalCompleteGraph_labels n he).1)
  change η≤|prefixC4PredictorRatio n G-8/3| at hBad
  rw [prefix_C4_four_sector_error n G hG] at hBad
  by_contra hMissing
  have hEntry (j : Fin 4) : |F n w j|<η/4 :=
    lt_of_not_ge (fun hj=>hMissing ⟨j,hj⟩)
  have hSum : ∑ j : Fin 4, |F n w j| < ∑ _j : Fin 4, η/4 :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _=>hEntry j)
  have hTriangle :
      |∑ j : Fin 4,F n w j|≤∑ j : Fin 4,|F n w j| :=
    Finset.abs_sum_le_sum_abs _ _
  have hBudget : (∑ _j : Fin 4, η/4)=η := by simp; ring
  exact (not_lt_of_ge hBad) (hTriangle.trans_lt (hSum.trans_eq hBudget))

#print axioms prefix_C4_four_sector_error
#print axioms prefix_C4_predictor_error_rank_law
#print axioms actual_rank_C4_error_tail_of_four_sector_limits
end
end JSP960.TrueFourCycle
