module

public import Response.SAT.Secants
public import Response.SAT.Crossing
public import Response.SAT.Compact
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Shape
open Observation
variable {ρ : ER.Law} {μ : ChannelLaw}

def prior (ρ : ER.Law) (i : ℕ) := ∫ x, x.val^i ∂ρ.toMeasure

structure Four (ρ : ER.Law) : Prop where
  first : prior ρ 1 ≤ 0.4292
  second : 0.2672 ≤ prior ρ 2
  third : prior ρ 3 ≤ 0.1919
  fourth : 0.1483 ≤ prior ρ 4

theorem Four.pos (h : Four ρ) : 0 < ∫ x, x.val * x.val ∂ρ.toMeasure := by
  simpa only [prior,sq] using lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.2672) h.second

theorem mean (hm : Calibrated ρ μ) (t : ℕ) : mixed μ 1 t = prior ρ (t+1) := by
  simpa only [mixed,mono,prior,pow_succ',pow_zero,mul_one] using
    (hm (fun x => x.val^t) (by fun_prop)).2

theorem jensen (hm : Calibrated ρ μ) (t : ℕ) : prior ρ (t+2) ≤ mixed μ 2 t := by
  have he : mixed μ 0 (t+2) = prior ρ (t+2) := by
    simpa [mixed,mono,prior] using (hm (fun x => x.val^(t+2)) (by fun_prop)).1
  have hh : mixed μ 1 (t+1) + mixed μ 1 (t+1) ≤ mixed μ 2 t + mixed μ 0 (t+2) := by
    unfold mixed
    rw [← integral_add (integrable _ _ _) (integrable _ _ _),
      ← integral_add (integrable _ _ _) (integrable _ _ _)]
    refine integral_mono ((integrable _ _ _).add (integrable _ _ _))
      ((integrable _ _ _).add (integrable _ _ _)) (fun z => ?_)
    simp only [mono,pow_zero,pow_succ]
    linarith only [mul_nonneg (sq_nonneg (z.2.val-z.1.val)) (pow_nonneg z.1.property.1 t)]
  rw [mean hm,he] at hh
  linarith

theorem shift (h : Four ρ) (k : ℕ) :
    0.77 * prior ρ (k+3) ≤ prior ρ (k+4) := by
  have hi (n : ℕ) : Integrable (fun x => x.val^n) ρ.toMeasure :=
    (show Continuous (fun x : ER.UnitInterval => x.val^n) by fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : 0.77^k*(prior ρ 4 - 0.77*prior ρ 3) ≤
      prior ρ (k+4) - 0.77*prior ρ (k+3) := by
    unfold prior
    rw [← integral_const_mul,← integral_sub (hi _) ((hi _).const_mul _),
      ← integral_const_mul,← integral_const_mul,← integral_sub (hi _) ((hi _).const_mul _)]
    refine integral_mono (((hi _).sub ((hi _).const_mul _)).const_mul _)
      ((hi _).sub ((hi _).const_mul _)) (fun x => ?_)
    simp only [pow_add]
    have hx := x.property.1
    have hh : 0 ≤ (x.val^k-0.77^k)*(x.val-0.77) := by
      rcases le_total x.val 0.77 with hv|hv
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (pow_le_pow_left₀ hx hv _))
          (sub_nonpos.mpr hv)
      exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (by norm_num) hv _)) (sub_nonneg.mpr hv)
    linarith only [mul_nonneg (pow_nonneg hx 3) hh]
  exact sub_nonneg.mp ((mul_nonneg (by positivity)
    (show 0 ≤ prior ρ 4 - 0.77*prior ρ 3 by linarith [h.third,h.fourth])).trans he)

theorem initial (h : Four ρ) (hm : Calibrated ρ μ) (hb : 0.368 ≤ mixed μ 2 0) (t : ℕ) :
    deficit μ t 0 ≤ 0.23 := by
  have hc := paired_moment hm h.pos 1 t
  unfold deficit
  rw [sub_le_comm,le_div_iff₀ hc]
  have hx : mixed μ 1 t - mixed μ 2 t ≤ mixed μ 1 0 - mixed μ 2 0 := by
    unfold mixed
    rw [← integral_sub (integrable _ _ _) (integrable _ _ _),
      ← integral_sub (integrable _ _ _) (integrable _ _ _)]
    refine integral_mono ((integrable _ _ _).sub (integrable _ _ _))
      ((integrable _ _ _).sub (integrable _ _ _)) (fun z => ?_)
    simp only [mono,pow_one,pow_zero,mul_one,← sub_mul]
    exact mul_le_of_le_one_right (sub_nonneg.mpr (show z.2.val^2 ≤ z.2.val by nlinarith [z.2.property.1,z.2.property.2]))
      (pow_le_one₀ z.1.property.1 z.1.property.2)
  rw [mean hm] at hx ⊢
  simp only [mean hm] at hx
  match t with
  | 0 => linarith [h.first]
  | 1 => linarith [h.first,h.second]
  | k+2 => linarith [shift h k,jensen hm (k+2)]

theorem calibrated (h : Four ρ) (hm : Calibrated ρ μ) (hb : 0.368 ≤ mixed μ 2 0) (t : ℕ)
    {s : ℝ} (ht : HasSum (fun i => coeff i * gain (deficit μ t i)) s) : 0 ≤ s :=
  let hc := paired_moment hm h.pos 1 t
  shape (mono_deficit hc) (secants hc) (initial h hm hb t) (nn_deficit hc) ht
end Response.SAT.Shape
