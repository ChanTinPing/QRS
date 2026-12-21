module

public import Response.SATSign.FaceHighTheta
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section

namespace Response.SATSign
open MeasureTheory Finset Set Filter
open Response.ER (UnitInterval Law)
open Response.SAT

noncomputable def realReadMoment (P : Law) (f : UnitInterval→ℝ) (j : ℕ) : ℝ :=
  ∫ u,(f u)^j ∂P.toMeasure

noncomputable def realReadLog (f : UnitInterval→ℝ) (u : Input) : ℝ :=
  -Real.log (1-f u.1*f u.2)

/-- A real signed read can range in (-1,1).  Integrate its log series
against any two independent arms; a single inverse survival absorbs
every power, including the alternating contributions. -/
theorem realRead_log_series (P Q : Law) (f : UnitInterval→ℝ) (hf : Measurable f)
    {g : UnitInterval→ℝ} (hI : Integrable (fun u=>(g u)⁻¹) P.toMeasure)
    (hp : ∀ᵐ u ∂P.toMeasure,0<g u ∧ g u≤1-|f u|)
    (hq : ∀ᵐ u ∂Q.toMeasure,|f u|≤1) :
    Integrable (realReadLog f) (independent P Q) ∧
      HasSum (fun n : ℕ=>realReadMoment P f (n+1)*realReadMoment Q f (n+1)/((n:ℝ)+1))
        (∫ u,realReadLog f u ∂independent P Q) := by
  let M := independent P Q
  let v (u : Input) := f u.1*f u.2
  have hv : Measurable v := (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  have hM : ∀ᵐ u:Input ∂M,0<g u.1 ∧ g u.1≤1-|v u| := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν:=Q.toMeasure)).ae hp,
      (Measure.quasiMeasurePreserving_snd (μ:=P.toMeasure)).ae hq] with u hu hu'
    refine ⟨hu.1,hu.2.trans ?_⟩
    unfold v
    rw [abs_mul]
    exact sub_le_sub_left (mul_le_of_le_one_right (abs_nonneg _) hu') _
  have hG : Integrable (fun u:Input=>(1-|v u|)⁻¹) M := by
    apply (hI.comp_fst Q.toMeasure).mono' (by fun_prop)
    filter_upwards [hM] with u hu
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.2 (hu.1.le.trans hu.2))]
    exact inv_anti₀ hu.1 hu.2
  have hs : ∀ᵐ u:Input ∂M,|v u|<1 := hM.mono fun _ h=>by linarith only [h.1,h.2]
  let G (n : ℕ) (u : Input) := v u^(n+1)/((n:ℝ)+1)
  have hSum : HasSum (fun n=>∫ u,G n u ∂M) (∫ u,realReadLog f u ∂M) := by
    apply hasSum_integral_of_dominated_convergence (F:=G) (fun n u=>|v u|^n)
    · intro n
      exact ((hv.pow_const _).div_const _).aestronglyMeasurable
    · intro n
      filter_upwards [hs] with u hu
      unfold G
      rw [Real.norm_eq_abs,abs_div,abs_pow,abs_of_nonneg (by positivity : 0≤(n:ℝ)+1)]
      exact (div_le_self (pow_nonneg (abs_nonneg _) _) (by linarith only [Nat.cast_nonneg (α:=ℝ) n])).trans
        (pow_le_pow_of_le_one (abs_nonneg _) hu.le (Nat.le_succ _))
    · exact hs.mono fun u hu=>summable_geometric_of_lt_one (abs_nonneg _) hu
    · exact hG.congr (hs.mono fun u hu=>(tsum_geometric_of_lt_one (abs_nonneg (v u)) hu).symm)
    · exact hs.mono fun u hu=>Real.hasSum_pow_div_log_of_abs_lt_one hu
  have hInt : Integrable (realReadLog f) M := by
    apply hG.mono' ((measurable_const.sub hv).log.neg.aestronglyMeasurable)
    filter_upwards [hs] with u hu
    have hu' := abs_lt.1 hu
    have hl : 0<1-v u := sub_pos.2 hu'.2
    have h₀ : 0<1-|v u| := sub_pos.2 hu
    have h1 := Real.log_le_sub_one_of_pos hl
    have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 hl)
    rw [Real.log_inv] at h2
    change ‖-Real.log (1-v u)‖ ≤ (1-|v u|)⁻¹
    rw [Real.norm_eq_abs,abs_le]
    have h3 : 1≤(1-|v u|)⁻¹ := (one_le_inv₀ h₀).2 (sub_le_self _ (abs_nonneg _))
    have h4 : (1-v u)⁻¹≤(1-|v u|)⁻¹ := inv_anti₀ h₀ (sub_le_sub_left (le_abs_self _) _)
    change -((1-|v u|)⁻¹)≤ -Real.log (1-v u) ∧ -Real.log (1-v u)≤(1-|v u|)⁻¹
    constructor <;> linarith
  refine ⟨hInt,hSum.congr_fun fun n=>?_⟩
  unfold G M independent v realReadMoment
  simp only [mul_pow,integral_div]
  rw [integral_prod_mul (fun u:UnitInterval=>(f u)^(n+1)) (fun u:UnitInterval=>(f u)^(n+1))]

/-- The squared, weighted moment-distance of the two signed arms. -/
noncomputable def realReadDist (P Q : Law) (f : UnitInterval→ℝ) : ℝ :=
  ∑' n:ℕ,(realReadMoment P f (n+1)-realReadMoment Q f (n+1))^2/((n:ℝ)+1)

theorem realRead_dist_quad (P Q : Law) (f : UnitInterval→ℝ) (hf : Measurable f)
    {g : UnitInterval→ℝ} (hIP : Integrable (fun u=>(g u)⁻¹) P.toMeasure)
    (hIQ : Integrable (fun u=>(g u)⁻¹) Q.toMeasure)
    (hp : ∀ᵐ u ∂P.toMeasure,0<g u ∧ g u≤1-|f u|)
    (hq : ∀ᵐ u ∂Q.toMeasure,0<g u ∧ g u≤1-|f u|) :
    HasSum (fun n : ℕ=>(realReadMoment P f (n+1)-realReadMoment Q f (n+1))^2/((n:ℝ)+1))
      ((∫ u,realReadLog f u ∂independent P P)-
        (∫ u,realReadLog f u ∂independent P Q)-
        (∫ u,realReadLog f u ∂independent Q P)+
        (∫ u,realReadLog f u ∂independent Q Q)) := by
  have hp' : ∀ᵐ u ∂P.toMeasure,|f u|≤1 := hp.mono fun _ h=>by linarith only [h.1,h.2]
  have hq' : ∀ᵐ u ∂Q.toMeasure,|f u|≤1 := hq.mono fun _ h=>by linarith only [h.1,h.2]
  refine ((((realRead_log_series P P f hf hIP hp hp').2.sub
    (realRead_log_series P Q f hf hIP hp hq').2).sub
    (realRead_log_series Q P f hf hIQ hq hp').2).add
    (realRead_log_series Q Q f hf hIQ hq hq').2).congr_fun fun n=>?_ 
  ring

end Response.SATSign
