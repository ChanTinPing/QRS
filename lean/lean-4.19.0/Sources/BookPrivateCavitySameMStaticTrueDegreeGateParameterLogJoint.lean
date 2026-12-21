module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterElementary
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set Finset
open scoped Classical BigOperators
noncomputable section

theorem DegreeGateParameterJet.logOneSub_joint (F : ℝ→DegreeGateParameterJet)
    (hF : JointContinuous F) (hV : ∀ a t,(F t).v a≠1) :
    JointContinuous (fun t=>(F t).logOneSub) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hF
  have hN (p : ℝ×ℝ) : 1-(F p.2).v p.1≠0 := sub_ne_zero.mpr (hV p.1 p.2).symm
  have hC : Continuous (fun p : ℝ×ℝ=>1-(F p.2).v p.1) := continuous_const.sub h₀
  have hD : Continuous (fun p : ℝ×ℝ=>(F p.2).d p.1/(1-(F p.2).v p.1)) :=
    h₁.div hC hN
  have hDD : Continuous (fun p : ℝ×ℝ=>(F p.2).dd p.1/(1-(F p.2).v p.1)) :=
    h₂.div hC hN
  have hDDD : Continuous (fun p : ℝ×ℝ=>(F p.2).ddd p.1/(1-(F p.2).v p.1)) :=
    h₃.div hC hN
  unfold JointContinuous logOneSub
  refine ⟨hC.log hN,hD.neg,?_,?_⟩
  · simpa only [degreeGateLogDenomDD,div_pow] using (hDD.add (hD.pow 2)).neg
  · unfold degreeGateLogDenomDDD
    have H := (hDDD.add ((((continuous_const (y:=(3:ℝ))).mul h₁).mul h₂).div (hC.pow 2)
      (fun p=>pow_ne_zero _ (hN p)))).add ((((continuous_const (y:=(2:ℝ))).mul (h₁.pow 3))).div (hC.pow 3)
      (fun p=>pow_ne_zero _ (hN p)))
    exact H.neg

theorem DegreeGateParameterJet.neg_joint (F : ℝ→DegreeGateParameterJet)
    (hF : JointContinuous F) : JointContinuous (fun t=>(F t).neg) :=
  ⟨hF.1.neg,hF.2.1.neg,hF.2.2.1.neg,hF.2.2.2.neg⟩

theorem DegreeGateParameterJet.add_joint (F G : ℝ→DegreeGateParameterJet)
    (hF : JointContinuous F) (hG : JointContinuous G) :
    JointContinuous (fun t=>(F t).add (G t)) :=
  ⟨hF.1.add hG.1,hF.2.1.add hG.2.1,hF.2.2.1.add hG.2.2.1,hF.2.2.2.add hG.2.2.2⟩

theorem DegreeGateParameterJet.exp_joint (F : ℝ→DegreeGateParameterJet)
    (hF : JointContinuous F) : JointContinuous (fun t=>(F t).exp) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hF
  exact ⟨(Real.continuous_exp.comp h₀),(Real.continuous_exp.comp h₀).mul h₁,(Real.continuous_exp.comp h₀).mul (h₂.add (h₁.pow 2)),
    (Real.continuous_exp.comp h₀).mul ((h₃.add ((continuous_const.mul h₁).mul h₂)).add (h₁.pow 3))⟩

theorem DegreeGateParameterJet.affineSum_joint {T : Type*} (c : ℝ→ℝ) (A : Finset T)
    (F : T→ℝ→DegreeGateParameterJet) (hc : Continuous c)
    (hF : ∀ q∈A,JointContinuous (F q)) :
    JointContinuous (fun t=>affineSum (c t) A (fun q=>F q t)) := by
  unfold JointContinuous affineSum
  exact ⟨(hc.comp continuous_snd).add (continuous_finset_sum _ (fun q hq=>(hF q hq).1)),
    continuous_finset_sum _ (fun q hq=>(hF q hq).2.1),
    continuous_finset_sum _ (fun q hq=>(hF q hq).2.2.1),
    continuous_finset_sum _ (fun q hq=>(hF q hq).2.2.2)⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
