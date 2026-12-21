module

public import Response.SATSign.FaceHighConstraint
@[expose] public section

namespace Response.SATSign
open Set Finset MeasureTheory

/-- The exact two low posterior moment restrictions from a single
bounded variable. They come from two nonnegative quadratic tests,
weighted by the report and by its complement. -/
theorem highPosterior_third {α : Type*} [MeasurableSpace α] {m : Measure α}
    [IsProbabilityMeasure m] (f : α→ℝ) (hF : ∀ᵐ u ∂m,f u∈Icc (0:ℝ) 1)
    (h₁ : Integrable f m) (h₂ : Integrable (fun u=>f u^2) m) (h₃ : Integrable (fun u=>f u^3) m)
    {μ M T : ℝ} (hμ : (∫ u,f u ∂m)=μ) (hM : (∫ u,f u^2 ∂m)=M)
    (hT : (∫ u,f u^3 ∂m)=T) (hμ0 : 0<μ) (hμ1 : μ<1) :
    M^2/μ≤T ∧ T≤M-(μ-M)^2/(1-μ) := by
  constructor
  · let c := M/μ
    have I₀ := h₂.const_mul (2*c)
    have I₁ := h₁.const_mul (c^2)
    have hp : 0≤∫ u,(f u^3-(2*c)*f u^2)+c^2*f u ∂m := by
      apply integral_nonneg_of_ae
      filter_upwards [hF] with u hu
      have h := mul_nonneg hu.1 (sq_nonneg (f u-c))
      change 0≤_ 
      nlinarith only [h]
    have hI : Integrable (fun u=>f u^3-(2*c)*f u^2) m := h₃.sub I₀
    have hmI := integral_sub h₃ I₀
    rw [integral_add hI I₁,hmI,integral_const_mul,integral_const_mul,hμ,hM,hT] at hp
    dsimp [c] at hp
    have he : T-(2*(M/μ))*M+(M/μ)^2*μ = T-M^2/μ := by
      field_simp [hμ0.ne']
      ring
    rwa [he,sub_nonneg] at hp
  · let c := (μ-M)/(1-μ)
    have I₀ := h₂.const_mul (1+2*c)
    have I₁ := h₁.const_mul (2*c+c^2)
    have I₂ : Integrable (fun _ : α => c^2) m := integrable_const _
    have hp : 0≤∫ u,(1+2*c)*f u^2-f u^3-(2*c+c^2)*f u+c^2 ∂m := by
      apply integral_nonneg_of_ae
      filter_upwards [hF] with u hu
      have h := mul_nonneg (sub_nonneg.2 hu.2) (sq_nonneg (f u-c))
      change 0≤_ 
      nlinarith only [h]
    have hI : Integrable (fun u=>(1+2*c)*f u^2-f u^3) m := I₀.sub h₃
    have hI' : Integrable (fun u=>(1+2*c)*f u^2-f u^3-(2*c+c^2)*f u) m := hI.sub I₁
    have hmI := integral_sub I₀ h₃
    have hmI' := integral_sub hI I₁
    rw [integral_add hI' I₂,hmI',hmI,integral_const_mul,integral_const_mul,
        integral_const,probReal_univ,one_smul,hμ,hM,hT] at hp
    dsimp [c] at hp
    have he : (1+2*((μ-M)/(1-μ)))*M-T-(2*((μ-M)/(1-μ))+((μ-M)/(1-μ))^2)*μ+((μ-M)/(1-μ))^2 =
        M-(μ-M)^2/(1-μ)-T := by
      field_simp [(sub_pos.2 hμ1).ne']
      ring
    rwa [he,sub_nonneg] at hp

theorem highPosterior_third_interval {μ M T μL μU l h : ℝ}
    (hμ : μ∈Icc μL μU) (hμ0 : 0<μ) (hμ1 : μ<1)
    (hM : M∈Icc l h) (hl : 0≤l) (hh : h≤μL)
    (hT : T∈Icc (M^2/μ) (M-(μ-M)^2/(1-μ))) :
    T∈Icc (l^2/μU) (h-(μL-h)^2/(1-μL)) := by
  have hU : 0<μU := hμ0.trans_le hμ.2
  have hL : 0<1-μL := sub_pos.2 (hμ.1.trans_lt hμ1)
  refine ⟨?_,?_⟩
  · have h₁ := div_le_div_of_nonneg_left (sq_nonneg l) hμ0 hμ.2
    have h₂ := div_le_div_of_nonneg_right (pow_le_pow_left₀ hl hM.1 2) hμ0.le
    exact (h₁.trans h₂).trans hT.1
  · have hD : μL-h≤μ-M := by linarith only [hμ.1,hM.2]
    have h₁ := div_le_div_of_nonneg_left (sq_nonneg (μL-h)) (sub_pos.2 hμ1) (sub_le_sub_left hμ.1 1)
    have h₂ := div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.2 hh) hD 2) (sub_pos.2 hμ1).le
    linarith only [hT.2,h₁.trans h₂,hM.2]

/-- The exact single warning insertion price. -/
theorem highWarning_addMark {a b z : ℝ} (ha : 0≤a) (hb : 0<b)
    (hb' : b≤1) (hz : z∈Icc (0:ℝ) 1) :
    b/(b+a*(1-z)*(1-b))-b/(b+a*(1-b)) =
      a*b*(1-b)*z/((b+a*(1-b))*(b+a*(1-z)*(1-b))) := by
  have hW : 0<b+a*(1-b) := add_pos_of_pos_of_nonneg hb (mul_nonneg ha (sub_nonneg.2 hb'))
  have hW' : 0<b+a*(1-z)*(1-b) :=
    add_pos_of_pos_of_nonneg hb (mul_nonneg (mul_nonneg ha (sub_nonneg.2 hz.2)) (sub_nonneg.2 hb'))
  field_simp [hW.ne',hW'.ne']
  ring

noncomputable def highWarning_increment (a b z : ℝ) :=
  a*b*(1-b)*z/((b+a*(1-b))*(b+a*(1-z)*(1-b)))

/-- Integrating the omitted independent mark factor costs only one inverse
power of its survival, not two: the numerator is linear in that factor. -/
theorem highWarning_dropCost {a b z y : ℝ}
    (ha : 0≤a) (hb : 0<b) (hb' : b≤1)
    (hz : z∈Icc (0:ℝ) 1) (hy : 0<y) (hy' : y≤1) :
    highWarning_increment (a*y) b z≤y⁻¹*highWarning_increment a b z := by
  let W := b+a*(1-b)
  let V := b+a*(1-z)*(1-b)
  let Wy := b+(a*y)*(1-b)
  let Vy := b+(a*y)*(1-z)*(1-b)
  have hW : 0<W := add_pos_of_pos_of_nonneg hb (mul_nonneg ha (sub_nonneg.2 hb'))
  have hV : 0<V := add_pos_of_pos_of_nonneg hb (mul_nonneg (mul_nonneg ha (sub_nonneg.2 hz.2)) (sub_nonneg.2 hb'))
  have hWy : y*W≤Wy := by dsimp [W,Wy]; nlinarith only [mul_nonneg hb.le (sub_nonneg.2 hy')]
  have hVy : y*V≤Vy := by dsimp [V,Vy]; nlinarith only [mul_nonneg hb.le (sub_nonneg.2 hy')]
  have hDen : y^2*(W*V)≤Wy*Vy := by
    rw [show y^2*(W*V)=(y*W)*(y*V) by ring]
    exact mul_le_mul hWy hVy (by positivity) ((mul_nonneg hy.le hW.le).trans hWy)
  have hn : 0≤a*b*(1-b)*z := mul_nonneg (mul_nonneg (mul_nonneg ha hb.le) (sub_nonneg.2 hb')) hz.1
  have hEq₁ : a*y*b*(1-b)*z=(a*b*(1-b)*z)*y := by ring
  have hEq₂ : y⁻¹*((a*b*(1-b)*z)/(W*V)) = ((a*b*(1-b)*z)*y)/(y^2*(W*V)) := by
    field_simp [hy.ne',hW.ne',hV.ne'] 
  unfold highWarning_increment
  change (a*y*b*(1-b)*z)/(Wy*Vy) ≤ y⁻¹*((a*b*(1-b)*z)/(W*V))
  rw [hEq₁,hEq₂]
  exact div_le_div_of_nonneg_left (mul_nonneg hn hy.le) (by positivity) hDen

end Response.SATSign
