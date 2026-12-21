module

public import Response.SATSign.MellinDerivative
public import Response.SATSign.InterpolationRemainder
public import Response.SATSign.PriorPowers
@[expose] public section

namespace Response.SATSign
open MeasureTheory Filter Set Finset Polynomial
open Response.ER (Law UnitInterval)

/-- The exact Mellin function of two independent draws; not an interpolation. -/
noncomputable def pairMellin (ρ : Law) : ℝ → ℝ :=
  mellinDerivative (Response.SAT.pushScalar Response.SAT.mult_cont ρ ρ) 0

theorem pairMellin_nat (ρ : Law) (h : ℕ) : pairMellin ρ (h:ℝ) = (lawMoment ρ h)^2 := by
  have hc : Continuous (fun x : UnitInterval => x.val^h) := continuous_subtypeVal.pow _
  unfold pairMellin mellinDerivative lawMoment
  simp only [mellinKernel,pow_zero,mul_one,Real.rpow_natCast]
  have hm : (Response.SAT.pushScalar Response.SAT.mult_cont ρ ρ).toMeasure =
      (Response.SAT.independent ρ ρ).map (Function.uncurry Response.SAT.mult) := rfl
  rw [hm, integral_map Response.SAT.mult_cont.measurable.aemeasurable hc.aestronglyMeasurable]
  change (∫ p : UnitInterval × UnitInterval, (p.1.val*p.2.val)^h
      ∂ρ.toMeasure.prod ρ.toMeasure) = _
  simp_rw [mul_pow]
  rw [pow_two]
  exact integral_prod_mul (μ := ρ.toMeasure) (ν := ρ.toMeasure)
    (fun x : UnitInterval => x.val^h) (fun x : UnitInterval => x.val^h)

theorem iterate_deriv_mellin_differentiableOn (ρ : Law) (k : ℕ) :
    DifferentiableOn ℝ ((deriv^[k]) (mellinDerivative ρ 0)) (Ioi 0) := by
  intro s hs
  have he : ((deriv^[k]) (mellinDerivative ρ 0)) =ᶠ[nhds s] mellinDerivative ρ k := by
    filter_upwards [Ioi_mem_nhds (mem_Ioi.mp hs)] with y hy
    exact iterate_deriv_mellin ρ k hy
  exact (he.hasDerivAt_iff.mpr (mellin_step ρ k (mem_Ioi.mp hs))).differentiableAt.differentiableWithinAt

theorem mellinDerivative_zero_nonneg (ρ : Law) (b : ℝ) : 0 ≤ mellinDerivative ρ 0 b := by
  apply integral_nonneg
  intro x
  simp only [mellinKernel,pow_zero,mul_one]
  exact Real.rpow_nonneg x.property.1 _

/-- Six-point interpolation is the n=6 case. Input b is an actual lower moment,
while a is the least nearby query; the two are deliberately not identified. -/
theorem mellin_interpolate {b a c : ℝ} (hb : 0 ≤ b) (ha : b < a) (ρ : Law)
    (n : ℕ) (hn : 0 < n) (x : Fin (n+1) → ℝ) (hx : StrictMono x)
    (t : Fin (n+1)) (hxI : ∀ i, x i ∈ Icc a c) :
    |mellinDerivative ρ 0 (x t) -
        (Lagrange.interpolate (univ.erase t) x (fun i => mellinDerivative ρ 0 (x i))).eval (x t)| ≤
        (mellinDerivative ρ 0 b)*(((n:ℝ)/(a-b))*Real.exp (-1))^n/(n.factorial:ℝ) *
          |∏ i ∈ univ.erase t, (x t-x i)| := by
  let S : Finset (Fin (n+1)) := univ.erase t
  let r := fun i => mellinDerivative ρ 0 (x i)
  let p := Lagrange.interpolate S x r
  have hS : S.card = n := by simp [S]
  have hinj : InjOn x S := hx.injective.injOn
  have hp : p.natDegree < n := by
    by_cases h0 : p=0
    · simpa [h0] using hn
    · have hd := Lagrange.degree_interpolate_lt (r:=r) hinj
      change p.degree < (S.card : WithBot ℕ) at hd
      rw [degree_eq_natDegree h0,hS] at hd
      exact WithBot.coe_lt_coe.mp hd
  have hfit : ∀ i ≠ t, p.eval (x i) = mellinDerivative ρ 0 (x i) := by
    intro i hi
    exact Lagrange.eval_interpolate_at_node r hinj (mem_erase.mpr ⟨hi,mem_univ i⟩)
  have hsub : Icc a c ⊆ Ioi (0:ℝ) := fun z hz => (hb.trans_lt ha).trans_le hz.1
  refine interpolation_error n hn x hx t hxI _ p hp hfit isOpen_Ioi hsub
      (fun k _ => iterate_deriv_mellin_differentiableOn ρ k)
      ((iterate_deriv_mellin_differentiableOn ρ n).continuousOn.mono hsub) ?_
  intro y hy
  have hbound := mellin_derivative_bound ρ hn hb (ha.trans_le hy.1)
  refine hbound.trans (mul_le_mul_of_nonneg_left ?_ (mellinDerivative_zero_nonneg ρ b))
  apply pow_le_pow_left₀ (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (ha.trans_le hy.1).le)) (Real.exp_pos _).le)
  exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr ha) (sub_le_sub_right hy.1 _))
      (Real.exp_pos _).le

/-- A genuine pair-law query can be replaced by the fixed six exact values,
with a remainder paid by the square of one integer moment. -/
theorem pairMellin_six {a c : ℝ} (b : ℕ) (ha : (b:ℝ) < a) (ρ : Law)
    (x : Fin 7 → ℝ) (hx : StrictMono x) (t : Fin 7) (hxI : ∀ i, x i ∈ Icc a c) :
    |pairMellin ρ (x t) - (Lagrange.interpolate (univ.erase t) x (fun i => pairMellin ρ (x i))).eval (x t)| ≤
      (lawMoment ρ b)^2 * ((6/(a-b))*Real.exp (-1))^6/720 *
      |∏ i ∈ univ.erase t, (x t-x i)| := by
  have h := mellin_interpolate (b := (b:ℝ)) (Nat.cast_nonneg _) ha
    (Response.SAT.pushScalar Response.SAT.mult_cont ρ ρ) 6 (by decide) x hx t hxI
  change _ ≤ pairMellin ρ (b:ℝ) * _ / _ * _ at h
  rw [pairMellin_nat] at h
  have hf : ((6:ℕ).factorial : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [hf] at h
  exact h

end Response.SATSign
