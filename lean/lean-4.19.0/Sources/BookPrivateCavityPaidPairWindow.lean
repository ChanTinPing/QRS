module

public import BookPrivateCavityBannedPairIntegration
public import BookSingleSurvivalOffPathTiming
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookSingleSurvival.OffPathTiming
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable local instance : DecidableEq Offer := Classical.decEq _

noncomputable def paidWindowMass (D s : ℝ) : ℝ :=
  Real.log (1+2*D*s)/(2*D)

theorem weight_integral_paid_window {D s : ℝ} (hD : 0 < D) (hs : s ∈ Icc 0 1) :
    (∫ t in (0:ℝ)..s, weight D t) = paidWindowMass D s := by
  have hInt : IntervalIntegrable (weight D) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr
      ((weight_continuousOn hD.le).integrableOn_Icc.mono_set
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)))
  let F := fun t : ℝ => Real.log (1 + 2*D*t) / (2*D)
  have hDer : ∀ t ∈ uIcc (0:ℝ) s, HasDerivAt F (weight D t) t := by
    intro t ht
    rw [uIcc_of_le hs.1] at ht
    have hL := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hD.le) ht.1
    have hV : 1 + 2 * D * t ≠ 0 := by linarith
    have hLin := ((hasDerivAt_id t).const_mul (2*D)).const_add 1
    have h := ((Real.hasDerivAt_log hV).comp t hLin).div_const (2*D)
    convert h using 1
    · rfl
    · unfold weight
      field_simp [show 2 * D ≠ 0 by positivity]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hDer hInt]
  simp [F,paidWindowMass]

theorem clock_paid_window_measure_eq (s : ℝ) (hs : s ∈ Icc 0 1) :
    clockMeasure.restrict (Iio s) = (volume : Measure ℝ).restrict (Ioc 0 s) := by
  rw [clock_restrict_strict_eq s hs,clockMeasure,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc_right hs.2)]

theorem weight_clock_paid_window {D s : ℝ} (hD : 0 < D) (hs : s ∈ Icc 0 1) :
    (∫⁻ t in Iio s, weightENN D t ∂clockMeasure) = ENNReal.ofReal (paidWindowMass D s) := by
  rw [clock_paid_window_measure_eq s hs,← weight_integral_paid_window hD hs,
    intervalIntegral.integral_of_le hs.1]
  have hI : IntegrableOn (weight D) (Ioc (0:ℝ) s) volume :=
    (weight_continuousOn hD.le).integrableOn_Icc.mono_set
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2))
  exact (ofReal_integral_eq_lintegral_ofReal hI
    ((ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono fun t ht =>
      (weight_pos hD.le (le_of_lt ht.1)).le)).symm

theorem paid_window_sandwich {D s α β : ℝ}
    (hD : 0 < D) (hs : s ∈ Icc 0 1) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (f : ℝ → ℝ≥0∞)
    (h : ∀ t ∈ Icc 0 1, α*weight D t ≤ (f t).toReal ∧ (f t).toReal ≤ β*weight D t)
    (hfin : ∀ t ∈ Icc 0 1, f t ≠ ⊤) :
    ENNReal.ofReal (α*paidWindowMass D s) ≤ (∫⁻ t in Iio s, f t ∂clockMeasure) ∧
    (∫⁻ t in Iio s, f t ∂clockMeasure) ≤ ENNReal.ofReal (β*paidWindowMass D s) := by
  have hPt : ∀ᵐ t ∂(clockMeasure.restrict (Iio s)),
      ENNReal.ofReal α * weightENN D t ≤ f t ∧ f t ≤ ENNReal.ofReal β * weightENN D t := by
    rw [clock_paid_window_measure_eq s hs]
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=s))] with t ht
    have ht' : t ∈ Icc 0 1 := ⟨ht.1.le,ht.2.trans hs.2⟩
    have he := h t ht'
    have hf := ENNReal.ofReal_toReal (hfin t ht')
    constructor
    · change ENNReal.ofReal α * ENNReal.ofReal (weight D t) ≤ _
      rw [← ENNReal.ofReal_mul hα,← hf]
      exact ENNReal.ofReal_le_ofReal he.1
    · change f t ≤ ENNReal.ofReal β * ENNReal.ofReal (weight D t)
      rw [← ENNReal.ofReal_mul hβ,← hf]
      exact ENNReal.ofReal_le_ofReal he.2
  have hLow := lintegral_mono_ae (hPt.mono (fun _ h => h.1))
  have hHigh := lintegral_mono_ae (hPt.mono (fun _ h => h.2))
  rw [lintegral_const_mul _ (weightENN_measurable D),weight_clock_paid_window hD hs,
    ← ENNReal.ofReal_mul hα] at hLow
  rw [lintegral_const_mul _ (weightENN_measurable D),weight_clock_paid_window hD hs,
    ← ENNReal.ofReal_mul hβ] at hHigh
  exact ⟨hLow,hHigh⟩

variable {Root : Type*} [Fintype Root] {g : Graph} {os : List Offer} {L : ℕ}

/-- Paid paired raw attempt ("child survives before the parent mark") has
the exact logarithmic scale on every mark window. -/
theorem paid_pair_call_mass_sandwich
    (c : Call Root g os L) (n : ℕ) {D s ε : ℝ} (hD : 0 < D) (hs : s ∈ Icc 0 1)
    (h : ∀ t ∈ Icc 0 1, (1-ε)^2*weight D t ≤ (callMass c n t).toReal ∧
      (callMass c n t).toReal ≤ (1+ε)^2*weight D t) :
    ENNReal.ofReal ((1-ε)^2*paidWindowMass D s) ≤
      (∫⁻ t in Iio s, callMass c n t ∂clockMeasure) ∧
    (∫⁻ t in Iio s, callMass c n t ∂clockMeasure) ≤
      ENNReal.ofReal ((1+ε)^2*paidWindowMass D s) := by
  apply paid_window_sandwich hD hs (sq_nonneg _) (sq_nonneg _) _ h
  intro t _
  unfold callMass
  exact measure_ne_top _ _

end JSP960.BookPrivateCavity

