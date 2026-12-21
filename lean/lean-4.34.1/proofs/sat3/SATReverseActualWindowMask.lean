module

public import SATReverseActualWindowFrontier
public import Mathlib.Probability.ConditionalProbability
@[expose] public section

/-! The comparison forgets the detailed shape at precisely one real
frontier address. It retains the visible outer Poisson shape and the
depth-k bare shape of all other descendants. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory ProbabilityTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def frontierOutside (k d : ℕ) {s : BareShape d} (lab : ShapeLeaves d s→BareShape k)
    (i : ShapeLeaves d s) : Set (ShapeLeaves d s→FieldWindow k) :=
  Set.univ.pi (fun j => if j=i then Set.univ else reportFibre (readBareShape k) (lab j))

theorem frontierOutside_measurable (k d : ℕ) {s : BareShape d}
    (lab : ShapeLeaves d s→BareShape k) (i : ShapeLeaves d s) :
    MeasurableSet (frontierOutside k d lab i) := by
  apply MeasurableSet.univ_pi
  intro j
  split
  · exact MeasurableSet.univ
  · exact reportFibre_measurable (readBareShape_measurable k) (lab j)

theorem frontierOutside_update (k d : ℕ) {s : BareShape d} (lab : ShapeLeaves d s→BareShape k)
    (i : ShapeLeaves d s) (z : ShapeLeaves d s→FieldWindow k) (z' : FieldWindow k) :
    Function.update z i z' ∈ frontierOutside k d lab i ↔ z ∈ frontierOutside k d lab i := by
  simp only [frontierOutside,Set.mem_univ_pi]
  constructor <;> intro h j <;> by_cases hj : j=i
  · simp [hj]
  · simpa [hj] using h j
  · simp [hj]
  · simpa [hj] using h j

theorem frontierOutside_with_last (k d : ℕ) {s : BareShape d}
    (lab : ShapeLeaves d s→BareShape k) (i : ShapeLeaves d s) :
    frontierOutside k d lab i ∩((fun z : ShapeLeaves d s→FieldWindow k => z i) ⁻¹'
        reportFibre (readBareShape k) (lab i)) =
      (cutWindow k d s) ⁻¹' reportFibre (readBareShape (k+d)) (cutBareShape k d s lab) := by
  rw [cutWindow_oldShape_cell]
  ext z
  simp only [frontierOutside,Set.mem_inter_iff,Set.mem_univ_pi,Set.mem_preimage]
  constructor
  · rintro ⟨hz,hi⟩ j
    by_cases h : j=i
    · simpa [h] using hi
    · simpa [h] using hz j
  · intro h
    refine ⟨fun j=>?_,h i⟩
    by_cases he : j=i
    · simp [he]
    · simpa [he] using h j

theorem cond_map_preimage_exact {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X→Y} (hf : Measurable f) {S : Set Y} (hS : MeasurableSet S) :
    ProbabilityTheory.cond (μ.map f) S = (ProbabilityTheory.cond μ (f ⁻¹' S)).map f := by
  rw [ProbabilityTheory.cond,ProbabilityTheory.cond,Measure.map_apply hf hS,
    Measure.restrict_map hf hS,Measure.map_smul _ hf.aemeasurable]

theorem actual_cut_given_prefix (k d : ℕ) (s : BareShape d) (hs : actualCutMass k d s≠0) :
    ProbabilityTheory.cond (bareWindowLaw (k+d)).toMeasure
        (reportFibre (readWindowPrefix k d) s) = (cutFrontier k d s).map (cutWindow k d s) := by
  rw [ProbabilityTheory.cond,physical_bare_window_restriction]
  change (actualCutMass k d s)⁻¹ • (actualCutMass k d s • _) = _
  rw [smul_smul,ENNReal.inv_mul_cancel hs (actualCutMass_ne_top k d s),one_smul]
  rfl

theorem actual_cut_full_given_prefix (k d : ℕ) (s : BareShape d)
    (lab : ShapeLeaves d s→BareShape k) (i : ShapeLeaves d s) (hs : actualCutMass k d s≠0) :
    ProbabilityTheory.cond (ProbabilityTheory.cond (bareWindowLaw (k+d)).toMeasure
        (reportFibre (readWindowPrefix k d) s))
        (reportFibre (readBareShape (k+d)) (cutBareShape k d s lab)) =
      (ProbabilityTheory.cond (cutFrontier k d s)
        (frontierOutside k d lab i ∩ ((fun z : ShapeLeaves d s→FieldWindow k => z i) ⁻¹'
          reportFibre (readBareShape k) (lab i)))).map (cutWindow k d s) := by
  rw [actual_cut_given_prefix k d s hs,
    cond_map_preimage_exact _ (cutWindow_measurable k d s) (reportFibre_measurable
      (readBareShape_measurable (k+d)) _),frontierOutside_with_last]

#print axioms actual_cut_full_given_prefix
#print axioms frontierOutside_update
end Response.SATModel.ReverseReport

namespace Response.SATModel.ReverseReport

def physicalMaskedShapeCell (k d : ℕ) (s : BareShape d) (lab : ShapeLeaves d s→BareShape k)
    (i : ShapeLeaves d s) : Set (FieldWindow (k+d)) :=
  (readBareShape (k+d)) ⁻¹' {w | ∃ u : ShapeLeaves d s→BareShape k,
    w=cutBareShape k d s u ∧ ∀ j≠i,u j=lab j}

theorem physicalMaskedShapeCell_measurable (k d : ℕ) (s : BareShape d)
    (lab : ShapeLeaves d s→BareShape k) (i : ShapeLeaves d s) :
    MeasurableSet (physicalMaskedShapeCell k d s lab i) :=
  (Set.to_countable _).measurableSet.preimage (readBareShape_measurable _)

theorem cutWindow_maskedShape_cell (k d : ℕ) (s : BareShape d) (lab : ShapeLeaves d s→BareShape k)
    (i : ShapeLeaves d s) :
    (cutWindow k d s) ⁻¹' physicalMaskedShapeCell k d s lab i = frontierOutside k d lab i := by
  ext z
  simp only [Set.mem_preimage,physicalMaskedShapeCell,cutWindow_fullShape,Set.mem_ofPred_eq,
    (cutBareShape_injective k d s).eq_iff,frontierOutside,Set.mem_univ_pi,reportFibre]
  constructor
  · rintro ⟨u,hu,h⟩ j
    by_cases hj : j=i
    · simp [hj]
    · rw [ite_eq_right hj,Set.mem_preimage,Set.mem_singleton_iff]
      exact (congrFun hu j).trans (h j hj)
  · intro H
    refine ⟨_,rfl,fun j hj=>?_⟩
    simpa only [ite_eq_right hj,Set.mem_preimage,Set.mem_singleton_iff] using H j

theorem actual_cut_masked_given_prefix (k d : ℕ) (s : BareShape d)
    (lab : ShapeLeaves d s→BareShape k) (i : ShapeLeaves d s) (hs : actualCutMass k d s≠0) :
    ProbabilityTheory.cond (ProbabilityTheory.cond (bareWindowLaw (k+d)).toMeasure
        (reportFibre (readWindowPrefix k d) s)) (physicalMaskedShapeCell k d s lab i) =
      (ProbabilityTheory.cond (cutFrontier k d s) (frontierOutside k d lab i)).map
        (cutWindow k d s) := by
  rw [actual_cut_given_prefix k d s hs,cond_map_preimage_exact _ (cutWindow_measurable k d s)
    (physicalMaskedShapeCell_measurable k d s lab i),cutWindow_maskedShape_cell]

def readBarePrefix (k : ℕ) : (d : ℕ)→BareShape (k+d)→BareShape d
  | 0,_ => ()
  | d+1,p => Prod.map
    (rawRead (Prod.map (readBarePrefix k d) (readBarePrefix k d)))
    (rawRead (Prod.map (readBarePrefix k d) (readBarePrefix k d))) p

theorem readWindowPrefix_eq_shaped (k d : ℕ) (z : FieldWindow (k+d)) :
    readWindowPrefix k d z=readBarePrefix k d (readBareShape (k+d) z) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rcases z with ⟨⟨m,u⟩,⟨n,v⟩⟩
    change readWindowPrefix k (d+1) _=readBarePrefix k (d+1) (readBareShape (k+d+1) _)
    rw [readWindowPrefix,readBareShape,readBarePrefix]
    simp [rawRead]
    exact ⟨funext (fun i=>Prod.ext (ih (u i).1) (ih (u i).2)),
      funext (fun i=>Prod.ext (ih (v i).1) (ih (v i).2))⟩

theorem readBarePrefix_of_graft (k d : ℕ) (s : BareShape d) (z : ShapeLeaves d s→BareShape k) :
    readBarePrefix k d (cutBareShape k d s z)=s := by
  induction d with
  | zero => cases s; rfl
  | succ d ih =>
    rcases s with ⟨⟨m,u⟩,⟨n,v⟩⟩
    simp [readBarePrefix,cutBareShape,rawRead,ih]

theorem physicalMaskedShapeCell_sub_prefix (k d : ℕ) (s : BareShape d)
    (lab : ShapeLeaves d s→BareShape k) (i : ShapeLeaves d s) :
    physicalMaskedShapeCell k d s lab i ⊆ reportFibre (readWindowPrefix k d) s := by
  intro z hz
  rcases hz with ⟨u,hu,_⟩
  change readWindowPrefix k d z=s
  rw [readWindowPrefix_eq_shaped,hu,readBarePrefix_of_graft]

theorem fullShape_sub_masked (k d : ℕ) (s : BareShape d)
    (lab : ShapeLeaves d s→BareShape k) (i : ShapeLeaves d s) :
    reportFibre (readBareShape (k+d)) (cutBareShape k d s lab) ⊆ physicalMaskedShapeCell k d s lab i := by
  intro z hz
  exact ⟨lab,hz,fun _ _=>rfl⟩

theorem actual_cut_masked_given (k d : ℕ) (s : BareShape d)
    (lab : ShapeLeaves d s→BareShape k) (i : ShapeLeaves d s) (hs : actualCutMass k d s≠0) :
    ProbabilityTheory.cond (bareWindowLaw (k+d)).toMeasure (physicalMaskedShapeCell k d s lab i) =
      (ProbabilityTheory.cond (cutFrontier k d s) (frontierOutside k d lab i)).map
        (cutWindow k d s) := by
  have h := actual_cut_masked_given_prefix k d s lab i hs
  rw [cond_cond_eq_cond_inter (reportFibre_measurable (readWindowPrefix_measurable k d) s)
    (physicalMaskedShapeCell_measurable k d s lab i),Set.inter_eq_right.mpr
       (physicalMaskedShapeCell_sub_prefix k d s lab i)] at h
  exact h

theorem actual_cut_full_given (k d : ℕ) (s : BareShape d)
    (lab : ShapeLeaves d s→BareShape k) (i : ShapeLeaves d s) (hs : actualCutMass k d s≠0) :
    ProbabilityTheory.cond (bareWindowLaw (k+d)).toMeasure
        (reportFibre (readBareShape (k+d)) (cutBareShape k d s lab)) =
      (ProbabilityTheory.cond (cutFrontier k d s)
        (frontierOutside k d lab i ∩ ((fun z : ShapeLeaves d s→FieldWindow k => z i) ⁻¹'
          reportFibre (readBareShape k) (lab i)))).map (cutWindow k d s) := by
  have h := actual_cut_full_given_prefix k d s lab i hs
  rw [cond_cond_eq_cond_inter (reportFibre_measurable (readWindowPrefix_measurable k d) s)
    (reportFibre_measurable (readBareShape_measurable (k+d)) _),Set.inter_eq_right.mpr
       ((fullShape_sub_masked k d s lab i).trans (physicalMaskedShapeCell_sub_prefix k d s lab i))] at h
  exact h

#print axioms actual_cut_full_given
#print axioms actual_cut_masked_given
end Response.SATModel.ReverseReport
