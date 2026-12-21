module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterProduct
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open MeasureTheory Set
noncomputable section

def DegreeGateParameterJet.JointContinuous (F : ℝ→DegreeGateParameterJet) : Prop :=
  Continuous (fun p : ℝ×ℝ=>(F p.2).v p.1) ∧
  Continuous (fun p : ℝ×ℝ=>(F p.2).d p.1) ∧
  Continuous (fun p : ℝ×ℝ=>(F p.2).dd p.1) ∧
  Continuous (fun p : ℝ×ℝ=>(F p.2).ddd p.1)

theorem DegreeGateParameterJet.const_joint (J : DegreeGateParameterJet)
    (h : Continuous J.v ∧ Continuous J.d ∧ Continuous J.dd ∧ Continuous J.ddd) :
    JointContinuous (fun _=>J) :=
  ⟨h.1.comp continuous_fst,h.2.1.comp continuous_fst,
    h.2.2.1.comp continuous_fst,h.2.2.2.comp continuous_fst⟩

theorem DegreeGateParameterJet.mul_joint (F G : ℝ→DegreeGateParameterJet)
    (hF : JointContinuous F) (hG : JointContinuous G) :
    JointContinuous (fun t=>(F t).mul (G t)) := by
  obtain ⟨f₀,f₁,f₂,f₃⟩ := hF
  obtain ⟨g₀,g₁,g₂,g₃⟩ := hG
  unfold JointContinuous
  dsimp only [mul]
  exact ⟨f₀.mul g₀,(f₁.mul g₀).add (f₀.mul g₁),
    ((f₂.mul g₀).add ((continuous_const.mul f₁).mul g₁)).add (f₀.mul g₂),
    (((f₃.mul g₀).add ((continuous_const.mul f₂).mul g₁)).add
      ((continuous_const.mul f₁).mul g₂)).add (f₀.mul g₃)⟩

theorem DegreeGateParameterJet.oneSub_joint (F : ℝ→DegreeGateParameterJet)
    (hF : JointContinuous F) : JointContinuous (fun t=>(F t).oneSub) :=
  ⟨continuous_const.sub hF.1,hF.2.1.neg,hF.2.2.1.neg,hF.2.2.2.neg⟩

theorem DegreeGateParameterJet.prod_joint {T : Type*} (F : T→ℝ→DegreeGateParameterJet)
    (L : List T) (hF : ∀ q∈L,JointContinuous (F q)) :
    JointContinuous (fun t=>prod (fun q=>F q t) L) := by
  induction L with
  | nil => exact const_joint (const 1) ⟨continuous_const,continuous_const,continuous_const,continuous_const⟩
  | cons q qs ih =>
    exact mul_joint (F q) _ (hF q (by simp)) (ih (fun w hw=>hF w (by simp [hw])))

theorem DegreeGateParameterJet.integral_joint (F : ℝ→DegreeGateParameterJet)
    (hF : JointContinuous F) : JointContinuous (integral F) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hF
  refine ⟨?_,?_,?_,?_⟩
  · exact intervalIntegral.continuous_parametric_primitive_of_continuous
      (μ:=volume) (a₀:=0) (f:=fun a t=>(F t).v a) h₀
  · exact intervalIntegral.continuous_parametric_primitive_of_continuous
      (μ:=volume) (a₀:=0) (f:=fun a t=>(F t).d a) h₁
  · exact intervalIntegral.continuous_parametric_primitive_of_continuous
      (μ:=volume) (a₀:=0) (f:=fun a t=>(F t).dd a) h₂
  · exact intervalIntegral.continuous_parametric_primitive_of_continuous
      (μ:=volume) (a₀:=0) (f:=fun a t=>(F t).ddd a) h₃

theorem DegreeGateParameterJet.integral_wellFormed_unit (F : ℝ→DegreeGateParameterJet) (b : ℝ)
    (hb : 0≤b) (h : JointContinuous F)
    (hD : ∀ t∈Ioc 0 b,(F t).WellFormed (Ioo 0 1)) :
    (integral F b).WellFormed (Ioo 0 1) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h
  let K := (Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) b)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C₁,hC₁⟩ := (hK.image h₁.norm).bddAbove
  obtain ⟨C₂,hC₂⟩ := (hK.image h₂.norm).bddAbove
  obtain ⟨C₃,hC₃⟩ := (hK.image h₃.norm).bddAbove
  apply integral_wellFormed F b C₁ C₂ C₃ hb _ isOpen_Ioo hD
  · intro a _
    have H : Continuous (fun t : ℝ=>(a,t)) := continuous_const.prodMk continuous_id
    exact ⟨(h₀.comp H).continuousOn,(h₁.comp H).continuousOn,
      (h₂.comp H).continuousOn,(h₃.comp H).continuousOn⟩
  · intro t ht a ha
    have ht' : (a,t)∈K := ⟨Ioo_subset_Icc_self ha,Ioc_subset_Icc_self ht⟩
    exact ⟨hC₁ ⟨_,ht',rfl⟩,hC₂ ⟨_,ht',rfl⟩,hC₃ ⟨_,ht',rfl⟩⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
