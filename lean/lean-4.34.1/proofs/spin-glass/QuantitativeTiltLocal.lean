module

public import QuantitativeTiltCenter
@[expose] public section

/-!
# Change of scale for the positive part of the normalized log moment

The mean positive fluctuation is half the mean absolute fluctuation,
giving coefficient two after the conditional Poincaré inequality.
-/

namespace QuantitativeTilt
open MeasureTheory Real GaussianFloor BorelTilt
open FiniteField (std)
open LocalField (av twice split_av)
noncomputable section

variable {I : Type} [Fintype I] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Ω → I → ℝ}

theorem change_of_scale (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    {v t a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) (htv : t ≤ v) :
    av v (fun x => max (moment μ A b x) 0) ≤
      av v (moment μ A b) - av v (moment μ A a) + 12*a/t + 2*t/b := by
  have hv := ht.trans_le htv
  have hb' := ha.trans_le hab
  have hti : t ∈ Set.Ioc (0:ℝ) (exp (log v)) := by rw [exp_log hv]; exact ⟨ht,htv⟩
  obtain ⟨e₁,i₁,h₁⟩ := split_av (measurable_moment hA hb a) (moment_bound hA hb ha) hv hti
  obtain ⟨e₂,i₂,h₂⟩ := split_av (measurable_moment hA hb b) (moment_bound hA hb hb') hv hti
  obtain ⟨e₃,i₃,_⟩ := split_av (f := fun x => max (moment μ A b x) 0) ((measurable_moment hA hb b).sup measurable_const)
    (LocalField.max_bound (moment_bound hA hb hb')) hv hti
  rw [← e₁, ← e₂, ← e₃]
  refine Localization.split h₁ h₂ (fun y x => moment_mono hA hb ha hab _)
    (by positivity) ?_ ?_ i₁ i₂ i₃
  · intro y
    exact (centered hA hb (diag (fun _ => √(v^2-t^2)) y) ha ht).1
  · intro y
    rw [show (2:ℝ)*(2*t/b) = 4*t/b by ring]
    exact (centered hA hb (diag (fun _ => √(v^2-t^2)) y) hb' ht).2

theorem local_estimate (hA : Measurable A) (hb : ∀ᵐ u ∂μ, A u ∈ ball I)
    {v t a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (ht : 0 < t) (htv : t ≤ v) :
    av v (fun x => max (moment μ A b x) 0) ≤
      av v (moment μ A b) - av v (moment μ A a) + 12*a/t + 4*t/b :=
  (change_of_scale hA hb ha hab ht htv).trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (by linarith) (ha.le.trans hab)))

end
end QuantitativeTilt
