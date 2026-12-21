module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterUniqueness
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterJoint
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem degree_gate_parameter_integral_flow (J F : ℝ→DegreeGateParameterJet)
    (S : ℝ) (hJ : DegreeGateParameterJet.JointContinuous J)
    (hF : DegreeGateParameterJet.JointContinuous F)
    (hJW : ∀ s∈Icc 0 S,(J s).WellFormed (Ioo (0:ℝ) 1))
    (hFW : ∀ s∈Icc 0 S,(F s).WellFormed (Ioo (0:ℝ) 1))
    (h0 : ∀ a∈Icc (0:ℝ) 1,(J 0).v a=0)
    (hD : ∀ a∈Icc (0:ℝ) 1,∀ s∈Ioo 0 S,HasDerivAt (fun u=>(J u).v a) ((F s).v a) s)
    (t : ℝ) (ht : t∈Icc 0 S) :
    let V := DegreeGateParameterJet.integral F t
    EqOn (J t).v V.v (Icc (0:ℝ) 1) ∧ EqOn (J t).d V.d (Icc (0:ℝ) 1) ∧
      EqOn (J t).dd V.dd (Icc (0:ℝ) 1) ∧ EqOn (J t).ddd V.ddd (Icc (0:ℝ) 1) := by
  intro V
  have hV : EqOn (J t).v V.v (Icc (0:ℝ) 1) := by
    intro a ha
    have hP : Continuous (fun s : ℝ=>(a,s)) := continuous_const.prodMk continuous_id
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hJ.1.comp hP).continuousOn
      (fun s hs=>hD a ha s ⟨hs.1,hs.2.trans_le ht.2⟩)
      ((hF.1.comp hP).intervalIntegrable 0 t)
    dsimp only [Function.comp_apply] at hI
    rw [h0 a ha,sub_zero] at hI
    exact hI.symm
  have hWV : V.WellFormed (Ioo (0:ℝ) 1) := DegreeGateParameterJet.integral_wellFormed_unit F t ht.1 hF
    (fun s hs=>hFW s ⟨hs.1.le,hs.2.trans ht.2⟩)
  obtain ⟨h₁,h₂,h₃⟩ := DegreeGateParameterJet.congr_on_open (J t) V _ isOpen_Ioo
    (hJW t ht) hWV (hV.mono Ioo_subset_Icc_self)
  have hInt := DegreeGateParameterJet.integral_joint F hF
  have hP : Continuous (fun a : ℝ=>(a,t)) := continuous_id.prodMk continuous_const
  exact ⟨hV,degree_gate_eqOn_closed_of_open (hJ.2.1.comp hP).continuousOn (hInt.2.1.comp hP).continuousOn h₁,
    degree_gate_eqOn_closed_of_open (hJ.2.2.1.comp hP).continuousOn (hInt.2.2.1.comp hP).continuousOn h₂,
    degree_gate_eqOn_closed_of_open (hJ.2.2.2.comp hP).continuousOn (hInt.2.2.2.comp hP).continuousOn h₃⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
