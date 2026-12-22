module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterDepth
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open MeasureTheory Set intervalIntegral
noncomputable section

theorem degree_gate_jet_exponential_barrier (t c b : ℝ) (ht : 0≤t) (hc : 0≤c) :
    (∫ u in (0:ℝ)..t, b*(c*Real.exp (b*u)))≤c*Real.exp (b*t) := by
  let F : ℝ→ℝ := fun u=>c*Real.exp (b*u)
  have hD (u : ℝ) : HasDerivAt F (b*F u) u := by
    unfold F
    convert (((hasDerivAt_id u).const_mul b).exp.const_mul c) using 1
    · rfl
    simp only [id_eq]
    ring
  have hF : Continuous F := by unfold F; fun_prop
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF.continuousOn
    (fun u _=>hD u) ((continuous_const.mul hF).intervalIntegrable 0 t)
  change (∫ u in (0:ℝ)..t,b*F u)=_ at hI
  change (∫ u in (0:ℝ)..t,b*F u)≤F t
  rw [hI,show F 0=c by simp [F]]
  exact sub_le_self _ hc

theorem degree_gate_jet_barrier_second (L u : ℝ) :
    L*(L*Real.exp (2*L*u))+L^2*(Real.exp (L*u))^2 =
    (2*L)*(L*Real.exp ((2*L)*u)) := by
  rw [←Real.exp_natCast_mul]
  norm_num
  ring

theorem degree_gate_jet_barrier_third (L u : ℝ) :
    L*((2*L^2)*Real.exp (3*L*u))+
    3*L^2*Real.exp (L*u)*(L*Real.exp (2*L*u))+L^3*(Real.exp (L*u))^3 =
    (3*L)*((2*L^2)*Real.exp ((3*L)*u)) := by
  rw [←Real.exp_natCast_mul]
  norm_num
  have h : Real.exp (L*u)*Real.exp (2*L*u)=Real.exp (3*L*u) := by
    rw [←Real.exp_add]
    congr 1
    ring
  calc
    _ = L*((2*L^2)*Real.exp (3*L*u))+3*L^3*(Real.exp (L*u)*Real.exp (2*L*u))+
      L^3*Real.exp (3*L*u) := by
        rw [show (3:ℝ)*(L*u)=3*L*u by ring]
        ring
    _ = _ := by rw [h]; ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
