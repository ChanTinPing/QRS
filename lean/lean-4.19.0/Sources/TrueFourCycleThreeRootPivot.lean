module

public import TrueFourCycleGateActivation
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Algebra.BigOperators.Intervals
@[expose] public section

/-! Exact signed one-coordinate expansion of a two-active covariance,
using physical raw-clock coordinates. Every pivot follows the same
address order and swaps the two independent copies of one type. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Filter
open scoped BigOperators
noncomputable section

abbrev RawTwoTape (d : ℕ) := (Fin d × Bool) → ℝ

def hybrid {d : ℕ} (x : RawTwoTape d) (j : ℕ) (i : Fin d) : ℝ :=
  x (i,if i.val < j then false else true)

def pointSwapIndex {d : ℕ} (i : Fin d) : Equiv.Perm (Fin d × Bool) :=
  Equiv.swap (i,false) (i,true)

def pointSwap {d : ℕ} (i : Fin d) (x : RawTwoTape d) : RawTwoTape d :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin d × Bool => ℝ) (pointSwapIndex i)).symm x

theorem pointSwap_measurable {d : ℕ} (i : Fin d) : Measurable (pointSwap i) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin d × Bool => ℝ) (pointSwapIndex i)).symm.measurable

theorem hybrid_measurable {d : ℕ} (j : ℕ) : Measurable (fun x : RawTwoTape d => hybrid x j) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (i,if i.val < j then false else true)

theorem pointSwap_apply {d : ℕ} (i : Fin d) (x : RawTwoTape d) (k : Fin d × Bool) :
    pointSwap i x k = x (pointSwapIndex i k) := by
  unfold pointSwap
  rfl

theorem hybrid_pointSwap_left {d : ℕ} (i : Fin d) (x : RawTwoTape d) :
    hybrid (pointSwap i x) i.val = hybrid x (i.val+1) := by
  funext j
  unfold hybrid
  rw [pointSwap_apply]
  by_cases h : j = i
  · subst j
    simp [pointSwapIndex]
  · have hlt : (j.val < i.val) ↔ (j.val < i.val+1) := by
      have hn : j.val ≠ i.val := fun h' => h (Fin.ext h')
      omega
    simp only [hlt,pointSwapIndex]
    rw [Equiv.swap_apply_of_ne_of_ne]
    · intro hh; exact h (congrArg Prod.fst hh)
    · intro hh; exact h (congrArg Prod.fst hh)

theorem hybrid_pointSwap_right {d : ℕ} (i : Fin d) (x : RawTwoTape d) :
    hybrid (pointSwap i x) (i.val+1) = hybrid x i.val := by
  funext j
  unfold hybrid
  rw [pointSwap_apply]
  by_cases h : j = i
  · subst j
    simp [pointSwapIndex]
  · have hlt : (j.val < i.val) ↔ (j.val < i.val+1) := by
      have hn : j.val ≠ i.val := fun h' => h (Fin.ext h')
      omega
    simp only [hlt,pointSwapIndex]
    rw [Equiv.swap_apply_of_ne_of_ne]
    · intro hh; exact h (congrArg Prod.fst hh)
    · intro hh; exact h (congrArg Prod.fst hh)

def pivotDiff {d : ℕ} (i : Fin d) (F : (Fin d → ℝ) → ℝ) (x : RawTwoTape d) : ℝ :=
  F (hybrid x (i.val+1)) - F (hybrid x i.val)

def leftDiff {d : ℕ} (i : Fin d) (F : (Fin d → ℝ) → ℝ) (x : RawTwoTape d) : ℝ :=
  F (hybrid x d) - F (hybrid (pointSwap i x) d)

theorem pivotDiff_antisym {d : ℕ} (i : Fin d) (F : (Fin d → ℝ) → ℝ) (x : RawTwoTape d) :
    pivotDiff i F (pointSwap i x) = -pivotDiff i F x := by
  unfold pivotDiff
  rw [hybrid_pointSwap_left,hybrid_pointSwap_right]
  exact (neg_sub _ _).symm

theorem pivotDiff_product {d : ℕ} (i : Fin d) (F G : (Fin d → ℝ) → ℝ) (x : RawTwoTape d) :
    pivotDiff i (fun y => F y*G y) x =
      pivotDiff i F x * G (hybrid x (i.val+1)) + F (hybrid x i.val) * pivotDiff i G x := by
  unfold pivotDiff
  ring

theorem pivotDiff_measurable {d : ℕ} (i : Fin d) {F : (Fin d → ℝ) → ℝ}
    (hF : Measurable F) : Measurable (pivotDiff i F) :=
  (hF.comp (hybrid_measurable _)).sub (hF.comp (hybrid_measurable _))

theorem leftDiff_measurable {d : ℕ} (i : Fin d) {F : (Fin d → ℝ) → ℝ}
    (hF : Measurable F) : Measurable (leftDiff i F) :=
  (hF.comp (hybrid_measurable _)).sub ((hF.comp (hybrid_measurable _)).comp (pointSwap_measurable _))

theorem measurePreserving_pointSwap {d : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (i : Fin d) :
    MeasurePreserving (pointSwap i) (PriorityClockLaw.clockMeasure μ) (PriorityClockLaw.clockMeasure μ) :=
  MeasurePreserving.symm (MeasurableEquiv.piCongrLeft (fun _ : Fin d × Bool => ℝ)
      (pointSwapIndex i)) (PriorityClockLaw.exchangeable μ (pointSwapIndex i))

private theorem integral_pointSwap {d : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (i : Fin d) (f : RawTwoTape d → ℝ) :
    (∫ x, f (pointSwap i x) ∂(PriorityClockLaw.clockMeasure μ)) =
      ∫ x, f x ∂(PriorityClockLaw.clockMeasure μ) := by
  exact (measurePreserving_pointSwap μ i).integral_comp
    (MeasurableEquiv.piCongrLeft (fun _ : Fin d × Bool => ℝ)
      (pointSwapIndex i)).symm.measurableEmbedding f

/-- Symmetric pivot coefficient for the physical raw-coordinate
telescope. Merely swapping a real triangle variable preserves the tape
law. The active terms carry opposite signs, not just absolute errors. -/
theorem pivot_polarization {d : ℕ} (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (i : Fin d) (F G : (Fin d → ℝ) → ℝ)
    (hInt : Integrable (fun x => F (hybrid x d) * pivotDiff i G x)
      (PriorityClockLaw.clockMeasure μ)) :
    (∫ x, F (hybrid x d) * pivotDiff i G x ∂(PriorityClockLaw.clockMeasure μ)) =
      (1/2:ℝ) * ∫ x, leftDiff i F x * pivotDiff i G x ∂(PriorityClockLaw.clockMeasure μ) := by
  let ν : Measure (RawTwoTape d) := PriorityClockLaw.clockMeasure μ
  let f (x : RawTwoTape d) : ℝ := F (hybrid x d) * pivotDiff i G x
  let g (x : RawTwoTape d) : ℝ := F (hybrid (pointSwap i x) d) * pivotDiff i G x
  have hNeg (x : RawTwoTape d) : f (pointSwap i x) = -g x := by
    simp only [f,g,pivotDiff_antisym,mul_neg]
  have hComp : Integrable (fun x => f (pointSwap i x)) ν :=
    ((measurePreserving_pointSwap μ i).integrable_comp hInt.aestronglyMeasurable).mpr hInt
  have hg : Integrable g ν := by
    apply hComp.neg.congr
    exact Filter.Eventually.of_forall fun x => by
      change -(f (pointSwap i x)) = g x
      rw [hNeg,neg_neg]
  have hIntegral : (∫ x, f x ∂ν) = -(∫ x, g x ∂ν) := by
    have h := integral_pointSwap μ i f
    change (∫ x, f (pointSwap i x) ∂ν) = (∫ x, f x ∂ν) at h
    simp_rw [hNeg,integral_neg] at h
    exact h.symm
  change (∫ x, f x ∂ν) = (1/2:ℝ) * ∫ x, leftDiff i F x * pivotDiff i G x ∂ν
  have he (x : RawTwoTape d) : leftDiff i F x * pivotDiff i G x = f x - g x := by
    unfold leftDiff f g
    ring
  simp_rw [he]
  rw [integral_sub hInt hg]
  linarith

end
end JSP960.TrueFourCycle
