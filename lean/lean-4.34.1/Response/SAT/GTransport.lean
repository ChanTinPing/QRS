module

public import Response.SAT.Row
public import Response.SAT.Transfer
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Barrier
open Trial
variable {X Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {K L : X → X → ℝ} {w : X → Ω → ℝ} {J : X → Ω → X} {B : ℝ}

structure Transport (μ : Measure Ω) (K L : X → X → ℝ)
    (w : X → Ω → ℝ) (J : X → Ω → X) : Prop where
  nn : ∀ i, ∀ᵐ z ∂μ, 0 ≤ w i z
  total : ∀ i, Integrable (w i) μ
  bound : ∀ i, (∫ z, w i z ∂μ) ≤ 1
  meas : ∀ i j, AEStronglyMeasurable (fun z => w i z*K j (J i z)) μ
  law : ∀ i j, L j i = ∫ z, w i z*K j (J i z) ∂μ

theorem Transport.lift (h : Transport μ K L w J) (hk : ∀ i j, |K i j| ≤ B)
    (i : X) (x : Trial X) :
    Integrable (fun z => w i z * form K x (point (J i z))) μ ∧
    form L x (point i) = ∫ z, w i z * form K x (point (J i z)) ∂μ := by
  induction x with
  | empty => simp [form,val]
  | point j =>
    refine ⟨?_,h.law i j⟩
    refine ((h.total i).mul_const B).mono' (h.meas i j) ?_
    filter_upwards [h.nn i] with z hz
    simp only [form,val,Real.norm_eq_abs,abs_mul,abs_of_nonneg hz]
    exact mul_le_mul_of_nonneg_left (hk _ _) hz
  | mix u v t hl hu h₁ h₂ =>
    have he (z : Ω) : w i z*form K (mix u v t hl hu) (point (J i z)) =
        (1-t)*(w i z*form K u (point (J i z)))+t*(w i z*form K v (point (J i z))) := by
      simp only [form,val]; ring
    simp only [he]
    have h₃ := h₁.1.const_mul (1-t)
    have h₄ := h₂.1.const_mul t
    refine ⟨h₃.add h₄,?_⟩
    rw [integral_add h₃ h₄,integral_const_mul,integral_const_mul,← h₁.2,← h₂.2]
    rfl

theorem Transport.row (h : Transport μ K L w J) (hk : ∀ i j, |K i j| ≤ B) :
    Row K L := by
  intro i x y r C _ hc he
  obtain ⟨hx,hx'⟩ := h.lift hk i x
  obtain ⟨hy,hy'⟩ := h.lift hk i y
  rw [hy',hx',← integral_const_mul,← integral_sub hy (hx.const_mul _)]
  refine le_trans (b := ∫ z, w i z*C ∂μ) ?_ ?_
  · rw [integral_mul_const]
    nlinarith only [mul_le_mul_of_nonpos_right (h.bound i) hc]
  apply integral_mono_ae ((h.total i).mul_const _) (hy.sub (hx.const_mul _))
  filter_upwards [h.nn i] with z hz
  simp only [Pi.sub_apply]
  linarith only [mul_le_mul_of_nonneg_left (he (J i z)) hz]

theorem Transport.bounded (h : Transport μ K L w J) (hk : ∀ i j, |K i j| ≤ B)
    (hb : 0 ≤ B) (i j : X) : |L i j| ≤ B := by
  rw [h.law]
  apply (abs_integral_le_integral_abs).trans
  apply le_trans (b := ∫ z, w j z*B ∂μ)
  · apply integral_mono_ae (h.lift hk j (point i)).1.abs ((h.total j).mul_const B)
    filter_upwards [h.nn j] with z hz
    rw [abs_mul,abs_of_nonneg hz]
    exact mul_le_mul_of_nonneg_left (hk _ _) hz
  rw [integral_mul_const]
  exact mul_le_of_le_one_left hb (h.bound j)

end Response.SAT.Barrier
#print axioms Response.SAT.Barrier.Transport.row
