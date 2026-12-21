module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterActualFlow
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Set Filter MeasureTheory intervalIntegral
open scoped Topology
noncomputable section

theorem degree_gate_parameter_integral_deriv_time (J F : ℝ→ℝ) (S s : ℝ)
    (hF : Continuous F) (h : ∀ t∈Icc 0 S,J t=∫ u in (0:ℝ)..t,F u)
    (hs : s∈Ioo 0 S) : HasDerivAt J (F s) s := by
  have hD := integral_hasDerivAt_right (hF.intervalIntegrable 0 s)
    hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  apply hD.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
  exact h x (Ioo_subset_Icc_self hx)

theorem DegreeGateParameterJet.joint_vec_section (F : ℝ→DegreeGateParameterJet)
    (hF : DegreeGateParameterJet.JointContinuous F) (a : ℝ) (k : Fin 4) :
    Continuous (fun t=>(F t).vec a k) := by
  have hP : Continuous (fun t : ℝ=>(a,t)) := continuous_const.prodMk continuous_id
  fin_cases k
  · exact hF.1.comp hP
  · exact hF.2.1.comp hP
  · exact hF.2.2.1.comp hP
  · exact hF.2.2.2.comp hP

theorem DegreeGateParameterJet.integral_vec (F : ℝ→DegreeGateParameterJet)
    (a t : ℝ) (k : Fin 4) :
    (DegreeGateParameterJet.integral F t).vec a k=(∫ u in (0:ℝ)..t,(F u).vec a k) := by
  fin_cases k <;> rfl

theorem DegreeGateParameterJet.vec_eq_of_all (F G : DegreeGateParameterJet)
    (a : ℝ) (k : Fin 4) (h₀ : F.v a=G.v a) (h₁ : F.d a=G.d a)
    (h₂ : F.dd a=G.dd a) (h₃ : F.ddd a=G.ddd a) :
    F.vec a k=G.vec a k := by
  fin_cases k
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
