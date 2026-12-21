module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterEndpoint
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Set
open scoped Topology
noncomputable section

theorem DegreeGateParameterJet.congr_on_open (F G : DegreeGateParameterJet) (U : Set ℝ)
    (hU : IsOpen U) (hF : F.WellFormed U) (hG : G.WellFormed U)
    (hV : EqOn F.v G.v U) :
    EqOn F.d G.d U ∧ EqOn F.dd G.dd U ∧ EqOn F.ddd G.ddd U := by
  have lift {f g x y : ℝ→ℝ} (hf : ∀ a∈U,HasDerivAt f (x a) a)
      (hg : ∀ a∈U,HasDerivAt g (y a) a) (hEq : EqOn f g U) : EqOn x y U := by
    intro a ha
    have hE : f=ᶠ[𝓝 a]g := (show ∀ᶠ b in 𝓝 a,b∈U from hU.mem_nhds ha).mono hEq
    exact (hf a ha).unique ((hg a ha).congr_of_eventuallyEq hE)
  have h₁ := lift (fun a ha=>(hF a ha).1) (fun a ha=>(hG a ha).1) hV
  have h₂ := lift (fun a ha=>(hF a ha).2.1) (fun a ha=>(hG a ha).2.1) h₁
  have h₃ := lift (fun a ha=>(hF a ha).2.2) (fun a ha=>(hG a ha).2.2) h₂
  exact ⟨h₁,h₂,h₃⟩

theorem degree_gate_eqOn_closed_of_open {f g : ℝ→ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (h : EqOn f g (Ioo 0 1)) : EqOn f g (Icc 0 1) := by
  have hc : closure (Ioo (0:ℝ) 1)=Icc 0 1 := closure_Ioo (by norm_num)
  exact h.of_subset_closure hf hg Ioo_subset_Icc_self (by rw [hc])

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
