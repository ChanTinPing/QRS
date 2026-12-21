module

public import SATDotNorthMinusPerspective
public import SATDotMomentCore
public import Response.SATModel.Orbit
@[expose] public section

/-! Use a single calibrated report law (later the product law).
Linearity of the calibration cancels exactly the slope of each
perspective. No conditional Jensen theorem is needed. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Perspective
open Response.ER (UnitInterval Law)
open Response.SAT Response.SATSign.DotMoment
open MeasureTheory

variable {v : ℝ} {ρ : Law} {μ : ChannelLaw}

def gain (μ : ChannelLaw) (v : ℝ) (s t : ℕ) :=
  ∫ p : Input, (F v s p.2 - F v s p.1)*price v t p.1 ∂μ.toMeasure

lemma dc (v : ℝ) : Continuous (d v) := by unfold d; fun_prop

lemma xc (hv : 0 ≤ v ∧ v < 1) : Continuous (x v) :=
  (continuous_const.sub continuous_subtypeVal).div (dc v) fun z => (d_pos hv z).ne'

lemma fc (hv : 0 ≤ v ∧ v < 1) (s : ℕ) : Continuous (F v s) :=
  (dc v).mul ((xc hv).pow s)

lemma pc (hv : 0 ≤ v ∧ v < 1) (t : ℕ) : Continuous (price v t) :=
  ((xc hv).pow t).div (dc v) fun z => (d_pos hv z).ne'

lemma uc (hv : 0 ≤ v ∧ v < 1) (s t : ℕ) : Continuous (upper v s t) :=
  ((xc hv).pow _).mul (continuous_const.sub ((xc hv).pow _))

lemma gain_int (hv : 0 ≤ v ∧ v < 1) (μ : ChannelLaw) (s t : ℕ) :
    Integrable (fun p : Input => (F v s p.2 - F v s p.1)*price v t p.1) μ.toMeasure :=
  compact_int (((fc hv s).comp continuous_snd |>.sub
    ((fc hv s).comp continuous_fst)).mul ((pc hv t).comp continuous_fst))

lemma cancel (hc : Calibrated ρ μ) {g : UnitInterval → ℝ} (hg : Continuous g) :
    Integrable (fun p : Input => (p.2.val-p.1.val)*g p.1) μ.toMeasure ∧
    (∫ p : Input, (p.2.val-p.1.val)*g p.1 ∂μ.toMeasure) = 0 := by
  obtain ⟨b,hb⟩ := isCompact_univ.bddAbove_image hg.abs.continuousOn
  exact weighted_cancel hc hg.measurable (L:=b) (fun z => hb ⟨z,Set.mem_univ _,rfl⟩)

theorem jensen (hc : Calibrated ρ μ) (hv : 0 ≤ v ∧ v < 1) (s t : ℕ) :
    0 ≤ gain μ v s t := by
  have hg : Continuous (fun z => slope v s z * price v t z) := by
    have hx := xc hv
    have hp := pc hv t
    unfold slope
    fun_prop
  obtain ⟨hi,he⟩ := cancel hc hg
  rw [← he]
  apply integral_mono hi (gain_int hv μ s t)
  intro p
  dsimp only
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [tangent hv s p.1 p.2]) (price_nn hv t _)

theorem refund (hc : Calibrated ρ μ) (hv : 0 ≤ v ∧ v < 1) (s t : ℕ) :
    gain μ v (s+1) t ≤ ∫ z, upper v s t z ∂ρ.toMeasure := by
  obtain ⟨hi,he⟩ := cancel hc (pc hv t)
  have hu : Integrable (fun p : Input => upper v s t p.1) μ.toMeasure :=
    compact_int ((uc hv s t).comp continuous_fst)
  rw [← (hc _ (uc hv s t)).1]
  unfold gain
  rw [← add_zero (∫ p : Input, _ ∂μ.toMeasure),← he,← integral_add (gain_int hv μ (s+1) t) hi]
  apply integral_mono ((gain_int hv μ (s+1) t).add hi) hu
  intro p
  dsimp only [Pi.add_apply]
  rw [← pay hv s t p.1]
  have hh := mul_le_mul_of_nonneg_right (chord hv s p.2) (price_nn hv t p.1)
  linarith only [hh]

theorem free (hc : Calibrated ρ μ) (hv : 0 ≤ v ∧ v < 1) (s t : ℕ) :
    gain μ v (s+1) t ≤ (s:ℝ) / (2.718*((t:ℝ)+1)) := by
  apply (refund hc hv s t).trans
  have h := integral_mono (compact_int (P:=ρ.toMeasure) (uc hv s t))
    (integrable_const _) (flat hv s t)
  simpa only [integral_const,probReal_univ,one_smul] using h

theorem paid (hc : Calibrated ρ μ) (hv : 0 ≤ v ∧ v < 1)
    (hr : Regular ρ) (ho : Response.SATModel.invMoment ρ ≤ 1.41) (s t : ℕ) :
    gain μ v (s+1) t ≤ (s:ℝ)*(1-v)*0.41 := by
  apply (refund hc hv s t).trans
  have h := integral_mono_ae (compact_int (P:=ρ.toMeasure) (uc hv s t))
    ((hr.2.sub (integrable_const (1:ℝ))).const_mul ((s:ℝ)*(1-v)))
    (hr.1.mono (fun z hz => odds hv s t z hz))
  change (∫ z, upper v s t z ∂ρ.toMeasure) ≤
    ∫ z : UnitInterval, (s:ℝ)*(1-v)*((1-z.val)⁻¹-1) ∂ρ.toMeasure at h
  rw [integral_const_mul,integral_sub hr.2 (integrable_const _),
    integral_const,probReal_univ,one_smul] at h
  apply h.trans
  exact mul_le_mul_of_nonneg_left (by unfold Response.SATModel.invMoment at ho; linarith only [ho])
    (mul_nonneg (Nat.cast_nonneg s) (sub_nonneg.mpr hv.2.le))

#print axioms jensen
#print axioms free
#print axioms paid
end Response.SATSign.Middle.NorthFinite.Perspective
