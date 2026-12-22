module

public import BookPrivateCavitySameMStaticTrueDegreeGateRegularReal
public import BookPrivateCavitySameMStaticTrueDegreeGateSharpClosedHit
public import TrueFourCycleIndependentOffFreshNativeSignedCoefficient
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open MeasureTheory Set JSP960.BookPrivateCavity
open scoped ENNReal BigOperators
noncomputable section
variable {E T : Type} [DecidableEq T]

/-- Specialize the *single occurrence* clock at a marked terminal
candidate, while keeping both descendant tapes at the original dial.
Replacing the type law μ(a) itself would incorrectly change copies
of the same physical triangle inside the child tapes. -/
def offFreshOrdinaryMarkLaw (C : Catalog (E:=E) (T:=T))
    (μ : T→Measure ℝ) (n : ℕ) (e : E) (a : T) :
    Measure (ℝ × (C.PrivateTape n (C.left e a) (some a) ×
      C.PrivateTape n (C.right e a) (some a))) :=
  clockMeasure.prod ((C.gatedTapeLaw μ n (C.left e a) (some a)).prod
    (C.gatedTapeLaw μ n (C.right e a) (some a)))

theorem off_fresh_terminal_ordinary_hit_exact
    (C : Catalog (E:=E) (T:=T)) (μ : T→Measure ℝ) [∀ a,IsProbabilityMeasure (μ a)]
    (n : ℕ) (e : E) (a : T) (t : ℝ) :
    offFreshOrdinaryMarkLaw C μ n e a (C.gatedHit n e a t) =
      C.gatedRegularHit μ n e a t := by
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  let B := pairedEvent (C.gatedChild n (C.left e a) a)
    (C.gatedChild n (C.right e a) a) t
  have hB : MeasurableSet B :=
    measurable_pairedEvent _ _ _ (measurable_gated_survival _ _ _ _) (measurable_gated_survival _ _ _ _)
  have hDis : Disjoint (Prod.fst ⁻¹' {(0:ℝ)}) B := by
    rw [Set.disjoint_left]
    rintro ⟨x,y⟩ hx hy
    have hx' : x=0 := hx
    have hPos : 0<x := hy.1.1
    exact hPos.ne' hx'
  have hZero : offFreshOrdinaryMarkLaw C μ n e a (Prod.fst ⁻¹' {(0:ℝ)})=0 := by
    rw [show Prod.fst ⁻¹' {(0:ℝ)} = {0} ×ˢ Set.univ from by ext; simp]
    simp [offFreshOrdinaryMarkLaw,Measure.prod_prod]
  change offFreshOrdinaryMarkLaw C μ n e a ((Prod.fst ⁻¹' {(0:ℝ)})∪B)=_
  rw [measure_union hDis hB,hZero,zero_add]
  exact paired_hit_mass clockMeasure
    (C.gatedTapeLaw μ n (C.left e a) (some a))
    (C.gatedTapeLaw μ n (C.right e a) (some a))
    (C.gatedChild n (C.left e a) a) (C.gatedChild n (C.right e a) a) t
    (measurable_gated_survival C n (C.left e a) (some a))
    (measurable_gated_survival C n (C.right e a) (some a))

/-- The terminal ordinary failure differs from one by the regular
hit allowance (e.g. 8*S/h on the sharp moving row). No 1−a factor
belongs to either named switch. -/
theorem off_fresh_terminal_ordinary_failure_relative
    (C : Catalog (E:=E) (T:=T)) (μ : T→Measure ℝ) [∀ a,IsProbabilityMeasure (μ a)]
    (n : ℕ) (e : E) (a : T) (t η : ℝ)
    (hHit : (C.gatedRegularHit μ n e a t).toReal≤η) :
    let ν := offFreshOrdinaryMarkLaw C μ n e a
    |(ν ((C.gatedHit n e a t)ᶜ)).toReal-1|≤η := by
  intro ν
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : IsProbabilityMeasure ν := by unfold ν offFreshOrdinaryMarkLaw; infer_instance
  rw [measure_compl (measurable_gated_hit C n e a t) (measure_ne_top _ _),measure_univ]
  rw [show ν (C.gatedHit n e a t)=C.gatedRegularHit μ n e a t from
    off_fresh_terminal_ordinary_hit_exact C μ n e a t]
  rw [ENNReal.toReal_sub_of_le (gated_regular_hit_le_one C μ n e a t) ENNReal.one_ne_top,
    ENNReal.toReal_one]
  rw [show 1-(C.gatedRegularHit μ n e a t).toReal-1=
    -(C.gatedRegularHit μ n e a t).toReal by ring,
    abs_neg,abs_of_nonneg ENNReal.toReal_nonneg]
  exact hHit

#print axioms off_fresh_terminal_ordinary_hit_exact
#print axioms off_fresh_terminal_ordinary_failure_relative
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
