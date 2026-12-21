module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterWeightBound
public import Mathlib.Analysis.Calculus.ContDiff.Operations
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def DegreeGateParameterJet.EvalSmooth (F : V→DegreeGateParameterJet) (a : V→ℝ) : Prop :=
  ContDiff ℝ 1 (fun z=>(F z).v (a z)) ∧
  ContDiff ℝ 1 (fun z=>(F z).d (a z)) ∧
  ContDiff ℝ 1 (fun z=>(F z).dd (a z)) ∧
  ContDiff ℝ 1 (fun z=>(F z).ddd (a z))

theorem DegreeGateParameterJet.affine_smooth (c m : ℝ) (a : V→ℝ)
    (ha : ContDiff ℝ 1 a) : EvalSmooth (fun _=>affine c m) a := by
  unfold EvalSmooth affine
  exact ⟨contDiff_const.add (contDiff_const.mul ha),contDiff_const,contDiff_const,contDiff_const⟩

theorem DegreeGateParameterJet.mul_smooth (F G : V→DegreeGateParameterJet) (a : V→ℝ)
    (hF : EvalSmooth F a) (hG : EvalSmooth G a) :
    EvalSmooth (fun z=>(F z).mul (G z)) a := by
  obtain ⟨f₀,f₁,f₂,f₃⟩ := hF
  obtain ⟨g₀,g₁,g₂,g₃⟩ := hG
  unfold EvalSmooth mul
  exact ⟨f₀.mul g₀,(f₁.mul g₀).add (f₀.mul g₁),
    ((f₂.mul g₀).add ((contDiff_const.mul f₁).mul g₁)).add (f₀.mul g₂),
    (((f₃.mul g₀).add ((contDiff_const.mul f₂).mul g₁)).add
      ((contDiff_const.mul f₁).mul g₂)).add (f₀.mul g₃)⟩

theorem DegreeGateParameterJet.oneSub_smooth (F : V→DegreeGateParameterJet) (a : V→ℝ)
    (hF : EvalSmooth F a) : EvalSmooth (fun z=>(F z).oneSub) a :=
  ⟨contDiff_const.sub hF.1,hF.2.1.neg,hF.2.2.1.neg,hF.2.2.2.neg⟩

theorem DegreeGateParameterJet.prod_smooth {T : Type*} (F : T→V→DegreeGateParameterJet)
    (L : List T) (a : V→ℝ) (hF : ∀ q∈L,EvalSmooth (F q) a) :
    EvalSmooth (fun z=>prod (fun q=>F q z) L) a := by
  induction L with
  | nil => exact ⟨contDiff_const,contDiff_const,contDiff_const,contDiff_const⟩
  | cons q qs ih =>
    exact mul_smooth (F q) _ _ (hF q (by simp)) (ih (fun w hw=>hF w (by simp [hw])))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
