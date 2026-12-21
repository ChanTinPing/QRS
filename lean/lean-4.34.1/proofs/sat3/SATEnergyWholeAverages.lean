module

public import SATEnergyWholeFlags
@[expose] public section
/-! Change of variables for signed prices from a positive averaging
identity. The test may be unbounded; both halves are integrable. -/
noncomputable section
open scoped Classical Topology ENNReal
open Finset MeasureTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge
set_option maxHeartbeats 500000

theorem carry_real {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (P : (X → ℝ≥0∞) → Y → ℝ≥0∞)
    (hm : ∀ f,Measurable f → Measurable (P f))
    (ha : ∀ f,Measurable f → (∫⁻ x,f x ∂μ) = ∫⁻ y,P f y ∂ν)
    {f : X → ℝ} (h : Measurable f) (hi : Integrable f μ) (g : Y → ℝ)
    (hg : ∀ y, g y = (P (fun x => ENNReal.ofReal (f x)) y).toReal -
      (P (fun x => ENNReal.ofReal (-f x)) y).toReal) :
    Integrable g ν ∧ (∫ x,f x ∂μ) = ∫ y,g y ∂ν := by
  have h₁ (u : X → ℝ) (hu : Measurable u) (hiu : Integrable u μ) :
      Integrable (fun y => (P (fun x => ENNReal.ofReal (u x)) y).toReal) ν ∧
      (∫ y,(P (fun x => ENNReal.ofReal (u x)) y).toReal ∂ν) =
        (∫⁻ x,ENNReal.ofReal (u x) ∂μ).toReal := by
    have hs := hm _ hu.ennreal_ofReal
    have ht : (∫⁻ x,ENNReal.ofReal (u x) ∂μ) < ∞ :=
      (lintegral_mono (fun x => ENNReal.ofReal_le_ofReal (le_abs_self (u x)))).trans_lt
        (by simpa only [← Real.norm_eq_abs,ofReal_norm,HasFiniteIntegral] using hiu.2)
    rw [ha _ hu.ennreal_ofReal] at ht ⊢
    exact ⟨integrable_toReal_of_lintegral_ne_top hs.aemeasurable ht.ne,
      integral_toReal hs.aemeasurable (ae_lt_top hs ht.ne)⟩
  obtain ⟨hp,ep⟩ := h₁ f h hi
  obtain ⟨hn,en⟩ := h₁ (fun x => -f x) h.neg hi.neg
  rw [funext hg]
  refine ⟨hp.sub hn,?_⟩
  rw [integral_sub hp hn,ep,en,integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]

theorem weight_split {I : Type} [Fintype I] (p f : I → ℝ) (hp : ∀ i,0 ≤ p i) :
    (∑ i,p i * f i) = (∑ i, ENNReal.ofReal (p i) * ENNReal.ofReal (f i)).toReal -
      (∑ i, ENNReal.ofReal (p i) * ENNReal.ofReal (-f i)).toReal  := by
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      ←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (hp i),←mul_sub,ENNReal.toReal_ofReal']
    rcases le_total 0 (f i) with hf|hf
    · simp [max_eq_left hf,max_eq_right (neg_nonpos.mpr hf)]
    simp [max_eq_right hf,max_eq_left (neg_nonneg.mpr hf)]


theorem flag_average {f : Flag → ℝ} (hf : Measurable f) (hi : Integrable f edgeFlags) :
    Integrable (flagExpect f) bareMarkLaw ∧
    (∫ z,f z ∂edgeFlags) = ∫ x,flagExpect f x ∂bareMarkLaw := by
  apply carry_real flagPlus (fun _ => flagPlus_meas) flag_enn hf hi
  exact fun x => weight_split (socketMass x.1) (fun i => f (attachBits x i)) (fun _ => measureReal_nonneg)

#print axioms flag_average
end Response.SATModel.ReverseReport.Cavity
