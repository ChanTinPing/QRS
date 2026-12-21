module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterSmooth
public import Mathlib.Analysis.Calculus.MeanValue
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set Metric
noncomputable section

def DegreeGateParameterJet.vec (F : DegreeGateParameterJet) (a : ℝ) : Fin 4→ℝ :=
  Fin.cases (F.v a) (Fin.cases (F.d a) (Fin.cases (F.dd a) (fun _=>F.ddd a)))

def DegreeGateParameterJet.freeze (v : Fin 4→ℝ) : DegreeGateParameterJet :=
  ⟨fun _=>v 0,fun _=>v 1,fun _=>v 2,fun _=>v 3⟩

theorem DegreeGateParameterJet.vec_zero (F : DegreeGateParameterJet) (a : ℝ) : F.vec a 0=F.v a := rfl
theorem DegreeGateParameterJet.vec_one (F : DegreeGateParameterJet) (a : ℝ) : F.vec a 1=F.d a := rfl
theorem DegreeGateParameterJet.vec_two (F : DegreeGateParameterJet) (a : ℝ) : F.vec a 2=F.dd a := rfl
theorem DegreeGateParameterJet.vec_three (F : DegreeGateParameterJet) (a : ℝ) : F.vec a 3=F.ddd a := rfl

theorem degree_gate_smooth_field_on_box {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [ProperSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : V→W) (hf : ContDiff ℝ 1 f) (R : ℝ) :
    ∃ L > (0:ℝ),∀ x∈closedBall (0:V) R,∀ y∈closedBall (0:V) R,
      ‖f x-f y‖ ≤ L*‖x-y‖ := by
  have hC := (isCompact_closedBall (0:V) R).image
    (hf.continuous_fderiv (by norm_num : (1:WithTop ℕ∞)≤1)).norm
  obtain ⟨B,hB⟩ := hC.bddAbove
  let L := max 1 B
  refine ⟨L,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro x hx y hy
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _=>
    hf.differentiable (by norm_num) x)
    (fun x hx=>le_trans (hB ⟨x,hx,rfl⟩) (le_max_right _ _))
    (convex_closedBall (0:V) R) hy hx

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
