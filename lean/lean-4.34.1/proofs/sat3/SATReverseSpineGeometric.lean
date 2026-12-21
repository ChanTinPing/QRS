module

public import SATReverseConditionalSpine
public import SATReverseENNTwoEnd
public import SATEnergyENNSquaredCertificate
@[expose] public section

noncomputable section
open scoped Classical ENNReal
open Set MeasureTheory Response.ER Response.SAT
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

theorem conditionalSpine_geometric :
    ∃ η : ℝ,0<η ∧ ∀ (n : ℕ) (x : UnitInterval), x.val∈Ioo (0:ℝ) 1 →
      (∫⁻ p,spineSquare n x p*ennEndWeight η (spineOut n x p) ∂spineLaw n) ≤
        (999/1000:ℝ≥0∞)^n * ennEndWeight η x := by
  obtain ⟨η,hη,hS⟩ := enn_actual_twoEnd_certified
  refine ⟨η,hη,?_⟩
  have h0 := ennEndWeight_measurable η
  suffices ∀ (n : ℕ) (x : UnitInterval),x.val∈Ioo (0:ℝ) 1 →
      conditionalSpineIter (ennEndWeight η) n x≤ (999/1000:ℝ≥0∞)^n*ennEndWeight η x by
    intro n x hx
    rw [conditionalSpine_integral h0]
    exact this n x hx
  intro n
  induction n with
  | zero => simp [conditionalSpineIter]
  | succ n ih =>
    intro x hx
    have h := ennActualSquaredStep_mono_active _ _ ih x hx
    rw [ennActualSquaredStep_scaling _ _ _ h0] at h
    refine h.trans ?_
    rw [pow_succ,mul_assoc]
    exact mul_le_mul' le_rfl (hS x hx)

#print axioms conditionalSpine_geometric
end Response.SATModel.ReverseReport

