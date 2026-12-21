module

public import BookPrivateCavitySameMStaticTrueDegreeAuxNormalize
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
noncomputable section

/-- One inflation parameter suffices for the real and restarted steps
separately. There is no need to multiply their two loss factors. -/
theorem aux_inflation_exponent_budget
    {r m δ ε : ℝ} (hr : 0≤r) (hm : 4≤m) (hδ : 0≤δ) (hδ1 : δ≤1/2)
    (hε : 0≤ε) :
    let β := r*(1+8*(δ+1/m))
    let b := 3*β/m
    r*((1+δ)/(1-δ))≤β ∧ r*m≤β*(m-2) ∧
    (b≤1/2 → β/(1-b)-r≤2*r*(8*(δ+1/m)+b)) ∧
    r-r*(1-ε)*(1-3/m)≤r*(ε+3/m) := by
  intro β b
  have hm0 : 0<m := by linarith
  have hm2 : 0<m-2 := by linarith
  have hδp : 0<1-δ := by linarith
  have hβ0 : 0≤β := by dsimp [β]; positivity
  refine ⟨?_,?_,?_,?_⟩
  · apply mul_le_mul_of_nonneg_left _ hr
    apply (div_le_iff₀ hδp).mpr
    nlinarith only [mul_nonneg hδ (show 0≤1-2*δ by linarith),
      mul_nonneg (show 0≤1/m by positivity) hδp.le]
  · have hu : (2:ℝ)≤8*(m-2)/m := by
      apply (le_div_iff₀ hm0).mpr
      linarith
    have hv := mul_nonneg hδ (show 0≤m-2 by linarith)
    have hx : m≤(1+8*(δ+1/m))*(m-2) := by
      have he : 8*(m-2)/m=8*(1/m)*(m-2) := by ring
      rw [he] at hu
      nlinarith only [hu,hv]
    exact (mul_le_mul_of_nonneg_left hx hr).trans_eq (by dsimp [β]; ring)
  · intro hb
    have hbp : 0<1-b := by linarith
    have hb0 : 0≤b := by dsimp [b]; positivity
    have he : β/(1-b)-r=r*(8*(δ+1/m)+b)/(1-b) := by
      dsimp only [β]
      field_simp [hbp.ne', hm0.ne']
      ring
    rw [he]
    calc
      _ ≤ r*(8*(δ+1/m)+b)/(1/2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      _ = _ := by ring
  · have h := mul_nonneg (mul_nonneg hr hε) (show 0≤3/m by positivity)
    nlinarith only [h]
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
