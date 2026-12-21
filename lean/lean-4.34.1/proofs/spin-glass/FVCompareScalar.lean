module

public import FVCompareMoments
public import FVCompareJet
@[expose] public section

/-! # One step of the comparison -/

namespace FVCompare
open MeasureTheory ProbabilityTheory Real
noncomputable section

def price (ν : Measure ℝ) (r : ℝ → ℝ) (τ : ℝ) :=
  1 + 512 * ∫ z, cost r τ z ∂joint ν

theorem price_pos (ν : Measure ℝ) (r : ℝ → ℝ) (τ : ℝ) : 0 < price ν r τ := by
  have h : 0 ≤ ∫ z, cost r τ z ∂joint ν :=
    integral_nonneg (fun z => by unfold cost; positivity)
  unfold price
  positivity

theorem bounded_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {F : α → ℝ} (hm : Measurable F) (hb : ∀ x, |F x| ≤ 1) :
    Integrable F μ := by
  exact (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {r : ℝ → ℝ} {τ K : ℝ}

theorem compare_one (hr : Shrink ν r τ K)
    (hi : Integrable id ν) (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν)
    {H : ℝ → ℝ} (hH : Measurable H) (hB : ∀ x, |H x| ≤ 1)
    {c b : ℝ} (hc : 0 ≤ c) (hb : c ≤ b)
    (hs : ∃ F, Smooth F ∧ ∀ x, H x = F (c*x)) :
    (∫ z, H z.1 ∂joint ν) ≤ (∫ z, H (repl r τ z) ∂joint ν) + price ν r τ * b^3 := by
  obtain ⟨F,hF,he⟩ := hs
  obtain ⟨A,B,ht⟩ := taylor hF hc hb
  obtain ⟨h₁,he₁⟩ := first_repl hr
  obtain ⟨h₂,he₂⟩ := second_repl hr
  have hx : Integrable (fun z => z.1) (joint ν) := hi.comp_fst _
  have hx₂ : Integrable (fun z => z.1^2) (joint ν) := (finite_second hv).comp_fst _
  have ha : Integrable (fun z => repl r τ z - z.1) (joint ν) := h₁.sub hx
  have hb' : Integrable (fun z => (repl r τ z)^2 - z.1^2) (joint ν) := h₂.sub hx₂
  have hzero : (∫ z, repl r τ z - z.1 ∂joint ν) = 0 := by
    rw [integral_sub h₁ hx, he₁, joint, integral_fun_fst (fun x => x), hm]
    simp
  have hzero' : (∫ z, (repl r τ z)^2 - z.1^2 ∂joint ν) = 0 := by
    rw [integral_sub h₂ hx₂, he₂, joint, integral_fun_fst (fun x => x^2)]
    simp
  have hh : Integrable (fun z => H (repl r τ z)) (joint ν) :=
    bounded_integrable (hH.comp (meas_repl hr.meas _)) (fun z => hB _)
  have hd := (integrable_cost hr hv).const_mul (512*b^3)
  have hg : Integrable (fun z => H (repl r τ z) - A*(repl r τ z - z.1)) (joint ν) :=
    hh.sub (ha.const_mul A)
  have hj : Integrable (fun z => H (repl r τ z) - A*(repl r τ z - z.1) -
      B*((repl r τ z)^2 - z.1^2)) (joint ν) := hg.sub (hb'.const_mul B)
  calc
    _ ≤ ∫ z, H (repl r τ z) - A*(repl r τ z - z.1) -
        B*((repl r τ z)^2 - z.1^2) + (512*b^3)*cost r τ z ∂joint ν := by
      refine integral_mono (bounded_integrable (hH.comp measurable_fst)
        (fun z => hB _)) (hj.add hd) (fun z => ?_)
      change H z.1 ≤ _
      rw [he, he, cost]
      linarith only [(abs_le.mp (ht z.1 (repl r τ z))).1]
    _ ≤ _ := by
      rw [integral_add hj hd, integral_sub hg (hb'.const_mul B),
        integral_sub hh (ha.const_mul A), integral_const_mul, integral_const_mul,
        integral_const_mul, hzero, hzero', price]
      linarith only [pow_nonneg (hc.trans hb) 3]

end
end FVCompare
