module

public import ERPosteriorPrice
@[expose] public section

/-! A one-sided entropy estimate for any finite packet with a bounded
conditional support under the first observation rule. -/
noncomputable section
namespace Response.ERLower.Information
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph ReportFixed
open scoped Classical Topology

variable {A : Type} [Fintype A] {Γ : Channel A} {h : ℕ}

local instance : IsProbabilityMeasure Γ.val := Γ.property

variable {X : Type} [Fintype X] (K L : Reader Γ) (B : Packet A X h)


def small (M : ℕ) :=
  ∀ᵐ q ∂Draw Γ h, (univ.filter (fun x => weight K B q x ≠ 0)).card ≤ M

theorem error_int : Integrable (fun q => error (weight K B q) (weight L B q)) (Draw Γ h) :=
  (continuous_finsetSum _ fun x _ => ((weight_cont K B x).sub
    (weight_cont L B x)).abs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem weight_gap :
    (∫ q, error (weight K B q) (weight L B q) ∂Draw Γ h) ≤
      avg B.law (fun x => ∑ i, K.gap L (B.request x i)) := by
  unfold error avg
  rw [integral_finsetSum]
  · apply sum_le_sum
    intro x _
    simp_rw [weight,← mul_sub,abs_mul,abs_of_nonneg (B.law.nonneg x)]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (K.likelihood_gap L _) (B.law.nonneg _)
  exact fun x _ => ((weight_cont K B x).sub (weight_cont L B x)).abs.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem hidden_gap {δ : ℝ} (pos : 0 < δ) (one : δ ≤ 1) {M : ℕ}
    (size : small K B M) :
    hidden K B ≤ hidden L B +
      (1+|Real.log δ|)*avg B.law (fun x => ∑ i, K.gap L (B.request x i)) + M*δ := by
  have mi (R : Reader Γ) := (missing_cont R B).integrable_of_hasCompactSupport
    (μ:=Draw Γ h) (HasCompactSupport.of_compactSpace _)
  have ti := (total_cont K B).integrable_of_hasCompactSupport
    (μ:=Draw Γ h) (HasCompactSupport.of_compactSpace _)
  have ei := (error_int K L B).const_mul (1+|Real.log δ|)
  have eq := integral_mono_ae (mi K) (((mi L).add ei).add (ti.mul_const (M*δ)))
    (size.mono fun q hq => smooth_upper (weight_nn K B q) (weight_nn L B q) pos one hq)
  simp only [Pi.add_apply] at eq
  have sum_int : Integrable (fun q => missing (weight L B q) +
      (1+|Real.log δ|)*error (weight K B q) (weight L B q)) (Draw Γ h) := (mi L).add ei
  rw [integral_add sum_int (ti.mul_const _),
    integral_add (mi L) ei,integral_const_mul,integral_mul_const,total_mass,one_mul] at eq
  exact eq.trans (add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (weight_gap K L B) (show 0 ≤ 1+|Real.log δ| by positivity)) _) _)

#print axioms hidden_gap
end Response.ERLower.Information
