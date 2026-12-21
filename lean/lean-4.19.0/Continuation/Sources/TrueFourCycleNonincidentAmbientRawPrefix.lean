module

public import TrueFourCycleNonincidentNativeRawTail
public import TrueFourCycleNonincidentNativeLocalPay
public import TrueFourCycleNonincidentActualCarrier
public import BookJointSurvivalMixedAnneal
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Catalog JSP960.CodegreeMomentAssembly MeasureTheory Filter
open scoped BigOperators Classical
open JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline
noncomputable section

/-- Averaging a uniform local outer-measure bound costs nothing under the
original prefix law: neither the good histories nor the eligible pivot are
conditioned on. -/
theorem nonincident_mixed_mass_of_pointwise {H I : Type*} [Fintype I]
    (Q : OutcomeLaw H) (off : I) (A : H→Set (ClockWithout off→ℝ)) (R : ℝ)
    (hA : ∀ h∈Q.outcomes,
      (PriorityClockLaw.clockMeasure clockMeasure (A h)).toReal≤R) :
    mixedClockMass Q (fun _=>PriorityClockLaw.clockMeasure clockMeasure) A≤R := by
  classical
  unfold mixedClockMass
  calc
    _ ≤ ∑ h∈Q.outcomes,Q.weight h*R := Finset.sum_le_sum fun h hh =>
      mul_le_mul_of_nonneg_left (hA h hh) (Q.weight_nonneg h hh)
    _ = R := by rw [←Finset.sum_mul,Q.total,one_mul]

theorem eventually_nonincident_ambient_raw_prefix
    : ∀ᶠ n : ℕ in atTop, ∀ {H I : Type*} [Fintype I]
      (Q : OutcomeLaw H) (off : I) (z : Offer) (seed : Finset Edge) (y : ℕ)
      (host : H→Graph) (good : H→Bool)
      (cfg : ∀ h,Option (NativeNonincidentCase I off z (host h) seed y n)),
      (∀ h∈Q.outcomes, ∀ K,cfg h=some K →
        K.os.toFinset.card≤n^3 ∧
        ∀ e,(incidence K.os.toFinset e).card≤sharedUpperRows n) →
      mixedClockMass Q (fun _=>PriorityClockLaw.clockMeasure clockMeasure)
        (fun h=>{x : ClockWithout off→ℝ | good h=true ∧ ∃ K,cfg h=some K ∧
          ¬nativeTerminalClockGate (nativeTerminalDepth n) (K.localTape x)})≤
        4*(n:ℝ)^(-20:ℝ) := by
  filter_upwards [eventually_native_masked_raw_gate_off_cost] with n hRaw
  intro H I hI Q off z seed y host good cfg hCard
  classical
  apply nonincident_mixed_mass_of_pointwise
  intro h hh
  cases hK : cfg h with
  | none => simp [hK]; positivity
  | some K =>
    rw [← hK]
    let S : Set (ClockWithout (K.label K.pivot,false)→ℝ) :=
      {x | ¬nativeTerminalClockGate (nativeTerminalDepth n)
        (fillOffClock (K.label K.pivot,false) 1 x)}
    let ν : Measure (ClockWithout off→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let μ : Measure (ClockWithout (K.label K.pivot,false)→ℝ) :=
      PriorityClockLaw.clockMeasure clockMeasure
    have hP : ν (K.localFree ⁻¹' S)≤μ S := by
      unfold ν μ
      convert proof_indexed_off_projection_upper K.embed off (K.label K.pivot,false) K.offType S using 1
      all_goals
        congr 2
        exact Subsingleton.elim _ _
    have hS : {x | good h=true ∧ ∃ J,cfg h=some J ∧
        ¬nativeTerminalClockGate (nativeTerminalDepth n) (J.localTape x)}
        ⊆K.localFree ⁻¹' S := by
      intro x hx
      obtain ⟨_,J,hJ,hFail⟩ := hx
      have e : J=K := Option.some.inj (hJ.symm.trans hK)
      subst J
      exact hFail
    have hLe : ν _≤μ S := (measure_mono hS).trans hP
    have hReal := ENNReal.toReal_mono (by unfold μ PriorityClockLaw.clockMeasure; exact measure_ne_top _ _) hLe
    have hBounds := hCard h hh K hK
    exact hReal.trans (hRaw K.os (K.label K.pivot) hBounds.1 hBounds.2)

#print axioms eventually_nonincident_ambient_raw_prefix
end
end JSP960.TrueFourCycle
