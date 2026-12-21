module

public import Response.SATModel.ArmOmission
@[expose] public section

noncomputable section
namespace Response.SATModel.Field.Mesh
open MeasureTheory Real Finset Pack
open ER (Law UnitInterval)
open SAT (Input independent fullValue W update)
open scoped RealInnerProductSpace Topology

open SATSign (invValue)

theorem gram_price {P : Law} (hp : Alive P) :
    (∫ z,site z ∂independent P P) = ⟪spectrum P,spectrum P⟫ := by
  have hb : Budget (independent P P) (reciprocal P) := by
    refine ⟨?_,?_,?_⟩
    · unfold independent
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hp.1,
        Measure.quasiMeasurePreserving_snd.ae hp.1] with u ha hb
      exact ⟨ha,hb⟩
    · change Integrable (fun z : Input => invValue z.1) (P.toMeasure.prod P.toMeasure)
      simpa only [mul_one] using
        hp.2.mul_prod (integrable_const (1:ℝ) (μ:=P.toMeasure))
    · have h := integral_prod_mul (μ := P.toMeasure) (ν := P.toMeasure)
        invValue (fun _ => (1:ℝ))
      simp only [mul_one,integral_const,probReal_univ,one_smul] at h
      exact h.le
  rw [independent,integral_prod site (site_approx.integ hb),spectrum,inner_int hp.letter]
  apply integral_congr_ae
  filter_upwards [hp.1] with x hx
  rw [real_inner_comm,inner_int hp.letter]
  apply integral_congr_ae
  filter_upwards [hp.1] with y hy
  rw [letter_pos hx,letter_pos hy,atom_inner,site,hitCost]
  congr 2
  unfold W;ring

abbrev FinitePrice : Prop :=
  ⟪lowerArm,lowerArm⟫ ∈ Set.Icc (0.78970001563865214:ℝ) 0.78970001563865218

abbrev FiniteGap : Prop :=
  ⟪lowerArm-spectrum surrogate,lowerArm-spectrum surrogate⟫ ≤
    0.00000000000000000000000000038

theorem finite_sum_price (hp : FinitePrice) : LedgerBox := by
  have h₁ : ‖lowerArm‖ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [←real_inner_self_eq_norm_sq]
    exact hp.2.trans (by norm_num)
  have h₂ : ‖spectrum (arm central trial)‖ ≤ 2 := by
    refine (norm_le_norm_sub_add _ lowerArm).trans ((add_le_add omission h₁).trans (by norm_num))
  have h₃ := abs_le.mp ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul omission h₂ (norm_nonneg _) (by norm_num)))
  have h₄ := abs_le.mp ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul h₁ omission (norm_nonneg _) zero_le_one))
  rw [inner_sub_left] at h₃
  rw [inner_sub_right] at h₄
  unfold LedgerBox ledger fullField
  rw [gram_price central_live]
  exact ⟨by linarith only [h₃.1,h₄.1,hp.1],by linarith only [h₃.2,h₄.2,hp.2]⟩

theorem bridge_gap (hg : FiniteGap) : Accurate := by
  have h : ‖lowerArm-spectrum surrogate‖ ≤ 0.0000000000000199 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [←real_inner_self_eq_norm_sq]
    exact hg.trans (by norm_num)
  exact (norm_sub_le_norm_sub_add_norm_sub _ lowerArm _).trans
    ((add_le_add omission h).trans (by norm_num))

theorem paired_grid (hp : FinitePrice) (hg : FiniteGap) : GridCertificate adjusted :=
  grid (bridge_gap hg) (finite_sum_price hp)

#print axioms paired_grid
end Response.SATModel.Field.Mesh
