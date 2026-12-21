module

public import SATReverseActualPairedRefreshBill
@[expose] public section

/-! XXV (5), odd half-step: the incoming clause conceals two
distinct physical children. Refresh them successively on a common
sample and compute the *joint* post-refresh marginal. No independence
of the old posterior fields is assumed. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory ProbabilityTheory Response.ER Response.SAT
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

instance refreshSource_zero_or_probability {I X : Type} [Fintype I] [MeasurableSpace X]
    (μ : Measure X) (i : I) (o : Set (I→X)) (v : Set X) :
    IsZeroOrProbabilityMeasure (refreshSource μ i o v) := by
  unfold refreshSource
  infer_instance

private theorem exact_refresh_update {I X : Type} [Fintype I] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (i : I)
    {outside : Set (I→X)} {oldRead : Set X}
    (hO : MeasurableSet outside) (hV : MeasurableSet oldRead)
    (hInvariant : ∀ p : (I→X)×X,Function.update p.1 i p.2∈outside ↔ p.1∈outside)
    (hAnchor : (Measure.pi (fun _ : I=>μ)) (outside ∩ ((fun x : I→X=>x i) ⁻¹' oldRead))≠0) :
    MeasurePreserving (fun p : (I→X)×X => Function.update p.1 i p.2)
      (refreshSource μ i outside oldRead)
      (ProbabilityTheory.cond (Measure.pi (fun _ : I=>μ)) outside) := by
  refine ⟨measurable_update',?_⟩
  have e := (refreshOraclePair_exact μ i measurable_id hO hV hInvariant hAnchor).2
  rw [Measure.map_map measurable_snd (refreshOraclePair_measurable i measurable_id),
    Measure.map_id] at e
  exact e

def dualOutside (k d : ℕ) {s : BareShape d} (lab : ShapeLeaves d s→BareShape k)
    (i j : ShapeLeaves d s) : Set (ShapeLeaves d s→FieldWindow k) :=
  Set.univ.pi (fun l => if l=i ∨ l=j then Set.univ else reportFibre (readBareShape k) (lab l))

theorem dualOutside_measurable (k d : ℕ) {s : BareShape d} (lab : ShapeLeaves d s→BareShape k)
    (i j : ShapeLeaves d s) : MeasurableSet (dualOutside k d lab i j) := by
  apply MeasurableSet.univ_pi
  intro l
  split
  · exact MeasurableSet.univ
  · exact reportFibre_measurable (readBareShape_measurable k) _

theorem dualOutside_update (k d : ℕ) {s : BareShape d} (lab : ShapeLeaves d s→BareShape k)
    (i j : ShapeLeaves d s) (z : ShapeLeaves d s→FieldWindow k) (x : FieldWindow k) :
    Function.update z j x ∈ dualOutside k d lab i j ↔ z ∈ dualOutside k d lab i j := by
  simp only [dualOutside,Set.mem_univ_pi]
  constructor <;> intro h l <;> by_cases hl : l=j
  · simp [hl]
  · simpa only [Function.update_of_ne hl] using h l
  · simp [hl]
  · simpa only [Function.update_of_ne hl] using h l

theorem dualOutside_second (k d : ℕ) {s : BareShape d} (lab : ShapeLeaves d s→BareShape k)
    (i j : ShapeLeaves d s) (hij : i≠j) :
    dualOutside k d lab i j ∩ ((fun z : ShapeLeaves d s→FieldWindow k => z j) ⁻¹'
      reportFibre (readBareShape k) (lab j)) = frontierOutside k d lab i := by
  ext z
  simp only [dualOutside,frontierOutside,Set.mem_inter_iff,Set.mem_univ_pi,Set.mem_preimage]
  constructor
  · rintro ⟨h,hj⟩ l
    by_cases hl : l=j
    · subst l
      simpa only [ite_eq_right (Ne.symm hij)] using hj
    · simpa only [hl,or_false] using h l
  · intro h
    refine ⟨fun l=>?_,?_⟩
    · by_cases hl : l=j
      · simp [hl]
      · simpa only [hl,or_false] using h l
    · simpa only [ite_eq_right (Ne.symm hij)] using h j

def physicalJointSource (k d : ℕ) (s : BareShape d) (lab : ShapeLeaves d s→BareShape k)
    (i : ShapeLeaves d s) :=
  (physicalWindowRefreshSource k d s lab i).prod (bareWindowLaw k).toMeasure

def replaceBoth {I X : Type} (i j : I) (p : ((I→X)×X)×X) :=
  Function.update (Function.update p.1.1 i p.1.2) j p.2

theorem joint_frontier_preserving (k d : ℕ) (s : BareShape d)
    (lab : ShapeLeaves d s→BareShape k) (i j : ShapeLeaves d s) (hij : i≠j)
    (hLive : (cutFrontier k d s)
      (frontierOutside k d lab i ∩ ((fun z : ShapeLeaves d s→FieldWindow k => z i) ⁻¹'
        reportFibre (readBareShape k) (lab i))) ≠ 0) :
    MeasurePreserving (replaceBoth i j) (physicalJointSource k d s lab i)
      (ProbabilityTheory.cond (cutFrontier k d s) (dualOutside k d lab i j)) := by
  have h1 := exact_refresh_update (bareWindowLaw k).toMeasure i
    (frontierOutside_measurable k d lab i) (reportFibre_measurable (readBareShape_measurable k) _)
    (fun p => frontierOutside_update k d lab i p.1 p.2) hLive
  have hmid : cutFrontier k d s (frontierOutside k d lab i) ≠ 0 := by
    intro e
    exact hLive (nonpos_iff_eq_zero.mp ((measure_mono Set.inter_subset_left).trans_eq e))
  have h2 := exact_refresh_update (bareWindowLaw k).toMeasure j
    (dualOutside_measurable k d lab i j)
    (reportFibre_measurable (readBareShape_measurable k) (lab j))
    (fun p => dualOutside_update k d lab i j p.1 p.2) (by
      rw [dualOutside_second k d lab i j hij]
      exact hmid)
  have hsource : refreshSource (bareWindowLaw k).toMeasure j (dualOutside k d lab i j)
      (reportFibre (readBareShape k) (lab j)) =
      (ProbabilityTheory.cond (cutFrontier k d s) (frontierOutside k d lab i)).prod
        (bareWindowLaw k).toMeasure := by
    unfold refreshSource
    rw [dualOutside_second k d lab i j hij,← cond_product_rect _ _
      (frontierOutside_measurable k d lab i) MeasurableSet.univ,cond_univ]
    rfl
  rw [hsource] at h2
  exact h2.comp (h1.prod (MeasurePreserving.id (bareWindowLaw k).toMeasure))

#print axioms joint_frontier_preserving
end Response.SATModel.ReverseReport
