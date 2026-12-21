module

public import SATReverseFinitePriorEstimate
public import SATReverseOracleTilt
@[expose] public section

/-! XXVI (9): scored experiments for product moments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER


abbrev Arena := PairHalf × Bool × Bool
def fields := Cground.prod signPair

instance Vground_prob : IsProbabilityMeasure Vground := by unfold Vground;infer_instance
instance Cground_prob : IsProbabilityMeasure Cground := by unfold Cground;infer_instance
instance fields_prob : IsProbabilityMeasure fields := by unfold fields;infer_instance

theorem paired_fields : MeasurePreserving bipartiteSplit fields (Vground.prod Vground) := by
  let κ := Kernel.const WholeHalf signs
  have e : (κ ∥ₖ κ) = Kernel.const PairHalf signPair := by
    apply Kernel.ext
    intro x
    rw [Kernel.parallelComp_apply]
    rfl
  have h := split_compProd_parallel wholeBareLaw wholeBareLaw κ κ
  rw [e,Measure.compProd_const,show κ=Kernel.const WholeHalf signs from rfl,
    Measure.compProd_const] at h
  exact ⟨bipartiteSplit_measurable,h⟩

theorem Lift.meas_value {X Q : Type} [MeasurableSpace X] [MeasurableSpace Q]
    {M : Measure X} {p : X→UnitInterval} {R : X→Bool→ProbabilityMeasure Q}
    {ν : SAT.ChannelLaw} (L : Lift M p R ν)
    (hp : Measurable p) (hr : ReaderMeas R) (n : ℕ) : Measurable (L.value n) := by
  have hm := (L.measurable.subtypeVal.pow_const n).stronglyMeasurable
  exact (hm.integral_kernel_prod_right' (κ:=mixKernel hp hr)).measurable

def frame (d : ℕ) (p : Arena) : Shape d × Bool × Bool :=
  ((actualShapeReport d p.1.1,actualShapeReport d p.1.2),p.2)

theorem frame_meas (d : ℕ) : Measurable (frame d) :=
  (((actualShapeReport_measurable d).prodMap (actualShapeReport_measurable d)).comp measurable_fst).prodMk
    measurable_snd

abbrev Family (d : ℕ) (Q : Type) [MeasurableSpace Q] :=
  Shape d × Bool × Bool → Bool → Bool → Measure Q

variable {d : ℕ} {ν κ : SAT.ChannelLaw} {K : Arms d}

def Arms.familyV (K : Arms d) : Family d (Output d × Output d) :=
  fun p=>parallel (K.left p.2.1 p.1.1) (K.left p.2.2 p.1.2)

def Arms.familyC (K : Arms d) : Family d (Output d) :=
  fun p=>join (K.right p.1)

instance familyV_prob (K : Arms d) (p : Shape d × Bool × Bool) (i j : Bool) :
    IsProbabilityMeasure (K.familyV p i j) := by unfold Arms.familyV parallel; infer_instance
instance familyC_prob (K : Arms d) (p : Shape d × Bool × Bool) (i j : Bool) :
    IsProbabilityMeasure (K.familyC p i j) := by unfold Arms.familyC join; infer_instance

def bill {Q : Type} [MeasurableSpace Q] (d n j : ℕ) (R : Family d Q) :=
  ∫ p : Arena,display n j (wholeShapeField d p.1.1) (wholeShapeField d p.1.2) (R (frame d p)) ∂fields

private theorem bill_integrand_measurable {Q : Type} [MeasurableSpace Q]
    (n j : ℕ) (R : Family d Q) :
    Measurable (fun t : Arena =>
      display n j (wholeShapeField d t.1.1) (wholeShapeField d t.1.2) (R (frame d t))) := by
  let v : Shape d × Bool × Bool → ℝ := fun u =>
    display n j (finiteShapeField d u.1.1) (finiteShapeField d u.1.2) (R u)
  have hv : Measurable v := measurable_of_countable v
  change Measurable (v ∘ frame d)
  exact hv.comp (frame_meas d)

private theorem arena_pair_fst : MeasurePreserving Prod.fst fields (wholeBareLaw.prod wholeBareLaw) :=
  measurePreserving_fst (μ:=wholeBareLaw.prod wholeBareLaw) (ν:=signPair)

private theorem arena_left : MeasurePreserving (fun t : Arena => t.1.1) fields wholeBareLaw :=
  measurePreserving_fst.comp arena_pair_fst

private theorem arena_right : MeasurePreserving (fun t : Arena => t.1.2) fields wholeBareLaw :=
  measurePreserving_snd.comp arena_pair_fst

theorem bill_gap {Q : Type} [MeasurableSpace Q] (n j : ℕ)
    (R : Family d Q) [∀ z i k,IsProbabilityMeasure (R z i k)]
    {f : Arena→ℝ} (hf : Measurable f)
    (he : ∀ᵐ t ∂fields,f t = display n j (t.1.1 0) (t.1.2 0) (R (frame d t))) :
    |bill d n j R - ∫ t,f t ∂fields| ≤ ((j:ℝ)+2)*(n+1:ℝ)*(meanGap d+meanGap d) := by
  let R' : Arena → Bool → Bool → Measure Q := fun t => R (frame d t)
  let hP : ∀ t i k, IsProbabilityMeasure (R' t i k) := fun t i k =>
    (inferInstance : IsProbabilityMeasure (R (frame d t) i k))
  exact @prior_approx Q Arena _ _ fields _ (fun t : Arena => t.1.1) (fun t : Arena => t.1.2)
    arena_left arena_right R' hP n j d f hf he (bill_integrand_measurable n j R)

#print axioms paired_fields
#print axioms Lift.meas_value
#print axioms bill_gap
end Response.SATModel.ReverseReport.Cavity
