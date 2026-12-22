module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterLog
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedTaylorExp
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set Finset
open scoped Classical BigOperators
noncomputable section

def DegreeGateParameterJet.neg (F : DegreeGateParameterJet) : DegreeGateParameterJet :=
  ⟨fun a=> -F.v a,fun a=> -F.d a,fun a=> -F.dd a,fun a=> -F.ddd a⟩

def DegreeGateParameterJet.add (F G : DegreeGateParameterJet) : DegreeGateParameterJet :=
  ⟨fun a=> F.v a+G.v a,fun a=> F.d a+G.d a,fun a=> F.dd a+G.dd a,fun a=> F.ddd a+G.ddd a⟩

def DegreeGateParameterJet.exp (F : DegreeGateParameterJet) : DegreeGateParameterJet :=
  ⟨fun a=>Real.exp (F.v a),fun a=>Real.exp (F.v a)*F.d a,
    fun a=>Real.exp (F.v a)*(F.dd a+(F.d a)^2),
    fun a=>Real.exp (F.v a)*(F.ddd a+3*F.d a*F.dd a+(F.d a)^3)⟩

theorem DegreeGateParameterJet.neg_wellFormed (F : DegreeGateParameterJet) (U : Set ℝ)
    (hF : F.WellFormed U) : F.neg.WellFormed U := by
  intro a ha
  obtain ⟨h₀,h₁,h₂⟩ := hF a ha
  exact ⟨h₀.neg,h₁.neg,h₂.neg⟩

theorem DegreeGateParameterJet.add_wellFormed (F G : DegreeGateParameterJet) (U : Set ℝ)
    (hF : F.WellFormed U) (hG : G.WellFormed U) : (F.add G).WellFormed U := by
  intro a ha
  obtain ⟨hF₀,hF₁,hF₂⟩ := hF a ha
  obtain ⟨hG₀,hG₁,hG₂⟩ := hG a ha
  exact ⟨hF₀.add hG₀,hF₁.add hG₁,hF₂.add hG₂⟩

theorem DegreeGateParameterJet.exp_wellFormed (F : DegreeGateParameterJet) (U : Set ℝ)
    (hF : F.WellFormed U) : F.exp.WellFormed U := by
  intro a ha
  obtain ⟨h₀,h₁,h₂⟩ := hF a ha
  refine ⟨h₀.exp,?_,?_⟩
  · convert h₀.exp.mul h₁ using 1
    · rfl
    simp only [exp]
    ring
  · convert h₀.exp.mul (h₂.add (h₁.pow 2)) using 1
    · rfl
    simp only [exp, Pi.add_apply, Pi.pow_apply]
    ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
