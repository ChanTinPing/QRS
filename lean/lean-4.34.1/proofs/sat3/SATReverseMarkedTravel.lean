module

public import SATReverseGenuineTravel
public import SATEnergyAppendedReportSplit
public import SATEnergyTrueMarkedInputProduct
@[expose] public section

/-! The unnormalized successful mark splits into the genuine unchanged
star and the two genuine clause endpoints.  This uses no independence
of the selected histories. -/
noncomputable section
open scoped Classical ENNReal
open Set MeasureTheory ProbabilityTheory Filter Response.ER
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def markedTravel (n j : ℕ) : Set MarkedPath :=
  {r | softRoot r ∧ ∃ b : Bool,
    j < (actualArm (bareFromHistory r) true).1 ∧
      warningRead r [(true,j,!b)] = true ∧ takeChild (true,j,b) r ∈ travelSet n}

theorem markedTravel_measurable (n j : ℕ) : MeasurableSet (markedTravel n j) := by
  rw [show markedTravel n j = {r | softRoot r} ∩
      ⋃ b : Bool, {r : MarkedPath | j < (actualArm (bareFromHistory r) true).1} ∩
        ({r | warningRead r [(true,j,!b)] = true} ∩ takeChild (true,j,b) ⁻¹' travelSet n) by
    ext r
    simp [markedTravel]]
  exact softRoot_measurable.inter (MeasurableSet.iUnion fun b =>
      (measurableSet_lt measurable_const
        ((actualArm_count_measurable true).comp bareFromHistory_measurable)).inter
        (((warningRead_measurable _) (measurableSet_singleton _)).inter
          ((travelSet_measurable n).preimage (takeChild_measurable _))))

def rawSoft (p : WholeHalf) : Set (ChildHistoryFamily p) :=
  assembledHalf p ⁻¹' {r | softRoot r}

theorem rawSoft_measurable (p : WholeHalf) : MeasurableSet (rawSoft p) :=
  softRoot_measurable.preimage (assembledHalf_measurable p)

theorem rawSoft_kept (p : WholeHalf) : rawSoft p ⊆ keptChildHistories p := by
  intro r hr
  change completeLocalSafe (assembledHalf p r) [] true ∧
    completeLocalSafe (assembledHalf p r) [] false at hr
  exact Or.inl ((assembledRoot_safe p r true).mp hr.1)

theorem selected_event_weight (p : WholeHalf) {S : Set MarkedPath} (hS : MeasurableSet S)
    (hp : assembledUnnormalized p = ENNReal.ofReal (windowNormalizer p) • halfFullKernel p) :
    rawChildHistories p ((assembledHalf p ⁻¹' S) ∩ keptChildHistories p) =
      ENNReal.ofReal (windowNormalizer p) * halfFullKernel p S := by
  have hv := congrArg (fun m : Measure MarkedPath => m S) hp
  rw [assembledUnnormalized,Measure.map_apply (assembledHalf_measurable p) hS,
    Measure.restrict_apply ((assembledHalf_measurable p) hS),_root_.smul_apply,smul_eq_mul] at hv
  exact hv

theorem rawSoft_mass (p : WholeHalf)
    (hp : assembledUnnormalized p = ENNReal.ofReal (windowNormalizer p) • halfFullKernel p)
    (hs : {r | softRoot r} =ᵐ[halfFullKernel p] halfSoftEvent (0 : Fin 3))
    (hC : halfFullKernel p (halfSoftEvent (0 : Fin 3)) = ENNReal.ofReal (bareRound.C p)) :
    rawChildHistories p (rawSoft p) =
      ENNReal.ofReal (windowNormalizer p) * ENNReal.ofReal (bareRound.C p) := by
  rw [← inter_eq_left.mpr (rawSoft_kept p),rawSoft,selected_event_weight p softRoot_measurable hp,
    measure_congr hs,hC]

theorem markedTravel_input_split (p : WholeStar) (e : WholeClauseHalf) :
    MeasurePreserving (fun r : ChildHistoryFamily (gatherStar (appendOpposite p e)) =>
      (restrictKeptReports p e r,(r (appendedChildAt p e false),r (appendedChildAt p e true))))
      (rawChildHistories (gatherStar (appendOpposite p e)))
      ((rawChildHistories (gatherStar p)).prod ((halfFullKernel e.1).prod (halfFullKernel e.2))) := by
  let μ : Bool → Measure MarkedPath := fun b => halfFullKernel (if b then e.2 else e.1)
  have h : MeasurePreserving (splitAppendedHistories p e)
      (rawChildHistories (gatherStar (appendOpposite p e)))
      ((rawChildHistories (gatherStar p)).prod (Measure.pi μ)) :=
    ⟨splitAppendedHistories_measurable p e,splitAppendedHistories_law p e⟩
  have ht := measurePreserving_pair (MeasurePreserving.id (rawChildHistories (gatherStar p)))
    (measurePreserving_piBool μ)
  exact ht.comp h

def sendsOne : Set MarkedPath := rootWarning ⁻¹' {true}

theorem sendsOne_measurable : MeasurableSet sendsOne :=
  rootWarning_measurable (measurableSet_singleton _)

theorem markedTravel_raw_charge (p : WholeStar) (e : WholeClauseHalf) (n : ℕ)
    (hChild : ∀ b : Bool, ∀ᵐ r ∂halfFullKernel (if b then e.2 else e.1),∀ d,
      (r d).1 = if b then e.2 else e.1) :
    let f := gatherStar (appendOpposite p e)
    let q := gatherStar p
    rawChildHistories f (assembledHalf f ⁻¹' markedTravel n p.1.1) ≤
      rawChildHistories q (rawSoft q) *
        (halfFullKernel e.1 (travelSet n) * halfFullKernel e.2 sendsOne +
         halfFullKernel e.1 sendsOne * halfFullKernel e.2 (travelSet n)) := by
  dsimp only
  let f := gatherStar (appendOpposite p e)
  let q := gatherStar p
  let split := fun r : ChildHistoryFamily f =>
      (restrictKeptReports p e r,(r (appendedChildAt p e false),r (appendedChildAt p e true)))
  let U := (rawSoft q ×ˢ (travelSet n ×ˢ sendsOne)) ∪
           (rawSoft q ×ˢ (sendsOne ×ˢ travelSet n))
  have hS : MeasurableSet U :=
    ((rawSoft_measurable q).prod ((travelSet_measurable n).prod sendsOne_measurable)).union
      ((rawSoft_measurable q).prod (sendsOne_measurable.prod (travelSet_measurable n)))
  have hb (b : Bool) : ∀ᵐ r ∂rawChildHistories f,∀ d,
      (r (appendedChildAt p e b) d).1 = indexedPhysicalHalf f (appendedChildAt p e b) := by
    have h := hChild b
    rw [← appendedChild_bare p e b] at h
    exact (measurePreserving_eval (μ := fun c : PhysicalChildIndex f =>
      halfFullKernel (indexedPhysicalHalf f c)) (appendedChildAt p e b)).quasiMeasurePreserving.ae h
  have hc : ∀ᵐ r ∂rawChildHistories f,∀ b d,
      (r (appendedChildAt p e b) d).1 = indexedPhysicalHalf f (appendedChildAt p e b) := by
    rw [ae_all_iff]; exact hb
  have hsub : ∀ᵐ r ∂rawChildHistories f,
      r ∈ assembledHalf f ⁻¹' markedTravel n p.1.1 → r ∈ split ⁻¹' U := by
    filter_upwards [hc] with r hr
    intro hp
    change softRoot (assembledHalf f r) ∧ ∃ b : Bool, _ ∧ _ ∧ _ at hp
    rcases hp with ⟨hs,b,_,hy,hx⟩
    have hs' : restrictKeptReports p e r ∈ rawSoft q := by
      change completeLocalSafe (assembledHalf q (restrictKeptReports p e r)) [] true ∧
        completeLocalSafe (assembledHalf q (restrictKeptReports p e r)) [] false
      exact ⟨(assembledRoot_safe _ _ true).mpr
        (appendOpposite_kept_safe p e r true ((assembledRoot_safe _ _ true).mp hs.1)),
        (assembledRoot_safe _ _ false).mpr
        (appendOpposite_kept_safe p e r false ((assembledRoot_safe _ _ false).mp hs.2))⟩
    have hX : r (appendedChildAt p e b) ∈ travelSet n := by
      change takeChild (physicalChildAddress f (appendedChildAt p e b)) (assembledHalf f r)
        ∈ travelSet n at hx
      rwa [takeChild_assembled f r _ (hr b)] at hx
    have hY : r (appendedChildAt p e (!b)) ∈ sendsOne := by
      change warningRead (assembledHalf f r)
        [physicalChildAddress f (appendedChildAt p e (!b))] = true at hy
      rw [assembledHalf_warning_child] at hy
      exact hy
    cases b
    · exact Or.inl ⟨hs',hX,hY⟩
    · exact Or.inr ⟨hs',hY,hX⟩
  have hm := markedTravel_input_split p e
  calc
    _ ≤ rawChildHistories f (split ⁻¹' U) := measure_mono_ae hsub
    _ = ((rawChildHistories q).prod ((halfFullKernel e.1).prod (halfFullKernel e.2))) U := by
      rw [← hm.map_eq,Measure.map_apply hm.measurable hS]
    _ ≤ _ := by
      refine (measure_union_le _ _).trans_eq ?_
      rw [Measure.prod_prod,Measure.prod_prod,Measure.prod_prod,Measure.prod_prod,mul_add]

#print axioms selected_event_weight
#print axioms markedTravel_raw_charge
end Response.SATModel.ReverseReport
