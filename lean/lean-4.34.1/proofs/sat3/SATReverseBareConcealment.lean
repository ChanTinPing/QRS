module

public import SATReverseActualVariableLimit
public import SATReverseActualClauseTilt
@[expose] public section

/-! A concealment is specified by the *larger* set of admissible
bare records. Its conditional measure is computed before introducing
the edge interaction. Equality of those sets implies exact equality
of the refreshed laws, even for previously unreachable records. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory ProbabilityTheory
open Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

structure BareConcealment (n : ℕ) (a : BareShape n) where
  cell : Set (FieldWindow n)
  measurable : MeasurableSet cell
  contains : reportFibre (readBareShape n) a ⊆ cell

namespace BareConcealment
variable {n : ℕ} {a a' : BareShape n}

def retain (n : ℕ) (a : BareShape n) : BareConcealment n a :=
  ⟨_,reportFibre_measurable (readBareShape_measurable _) _,Subset.rfl⟩

def conceal (n : ℕ) (a : BareShape n) : BareConcealment n a :=
  ⟨univ, MeasurableSet.univ,subset_univ _⟩

def single (k d : ℕ) (s : BareShape d) (lab : ShapeLeaves d s→BareShape k)
    (i : ShapeLeaves d s) : BareConcealment (k+d) (cutBareShape k d s lab) :=
  ⟨_,physicalMaskedShapeCell_measurable k d s lab i,fullShape_sub_masked k d s lab i⟩

def joint (k d : ℕ) (s : BareShape d) (lab : ShapeLeaves d s→BareShape k)
    (i j : ShapeLeaves d s) : BareConcealment (k+d) (cutBareShape k d s lab) :=
  ⟨_,dualMaskedShapeCell_measurable k d s lab i j,by
    intro w hw
    exact ⟨lab,hw,fun _ _ _=>rfl⟩⟩

def law (c : BareConcealment n a) :=
  ProbabilityTheory.cond (bareWindowLaw n).toMeasure c.cell

instance law_finite (c : BareConcealment n a) : IsFiniteMeasure c.law := by
  unfold law
  infer_instance

theorem law_agrees (c : BareConcealment n a) (c' : BareConcealment n a')
    (h : c.cell=c'.cell) : c.law=c'.law := by rw [law,law,h]

theorem law_absoluteContinuous (c : BareConcealment n a) : finiteBareCell n a ≪ c.law := by
  let S := reportFibre (readBareShape n) a
  have hs : MeasurableSet S := reportFibre_measurable (readBareShape_measurable _) _
  change ProbabilityTheory.cond (bareWindowLaw n).toMeasure S ≪
    ProbabilityTheory.cond (bareWindowLaw n).toMeasure c.cell
  have hsub : S ⊆ c.cell := c.contains
  rw [← Set.inter_eq_right.mpr hsub,← cond_cond_eq_cond_inter c.measurable hs]
  exact ProbabilityTheory.cond_absolutelyContinuous

theorem joint_same_visible (k d : ℕ) (s : BareShape d) (lab lab' : ShapeLeaves d s→BareShape k)
    (i j : ShapeLeaves d s) (h : ∀ l,l≠i→l≠j→lab l=lab' l) :
    (joint k d s lab i j).law=(joint k d s lab' i j).law := by
  apply law_agrees
  ext w
  constructor
  · rintro ⟨u,hu,hv⟩
    exact ⟨u,hu,fun l hi hj=>(hv l hi hj).trans (h l hi hj)⟩
  · rintro ⟨u,hu,hv⟩
    exact ⟨u,hu,fun l hi hj=>(hv l hi hj).trans (h l hi hj).symm⟩

theorem single_same_visible (k d : ℕ) (s : BareShape d) (lab lab' : ShapeLeaves d s→BareShape k)
    (i : ShapeLeaves d s) (h : ∀ l,l≠i→lab l=lab' l) :
    (single k d s lab i).law=(single k d s lab' i).law := by
  apply law_agrees
  ext w
  constructor
  · rintro ⟨u,hu,hv⟩
    exact ⟨u,hu,fun l hi=>(hv l hi).trans (h l hi)⟩
  · rintro ⟨u,hu,hv⟩
    exact ⟨u,hu,fun l hi=>(hv l hi).trans (h l hi).symm⟩

#print axioms law_absoluteContinuous
#print axioms joint_same_visible
#print axioms single_same_visible
end BareConcealment
end Response.SATModel.ReverseReport
