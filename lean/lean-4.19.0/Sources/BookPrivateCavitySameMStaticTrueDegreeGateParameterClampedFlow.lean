module

public import BookPrivateCavitySameMStaticTrueDegreeGateParameterClampedRegular
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset Filter JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped ENNReal Classical BigOperators Topology
noncomputable section
variable {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]

theorem degree_gate_parameter_clamped_value_flow (C : Catalog (E:=E) (T:=T)) (τ : T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState E T))
    (hM : Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (a : ℝ) (ha : a∈Icc (0:ℝ) 1)
    (h S : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h)
    (H : ∀ e q,q∈C.offers e→q∈C.offers (C.left e q) ∧ q∈C.offers (C.right e q))
    (s : ℝ) (hs : s∈Ioo 0 S) :
    let Z := C.degreeGateParameterClampedLog M h S
    let Y := degreeGateParameterClampedHit M h S
    (∀ e,HasDerivAt (fun u=>(Z u e).v a) (C.degreeGateParameterLogForce τ (Z s) (Y s) h e |>.v a) s) ∧
    (∀ e q,q∈C.offers e→
      HasDerivAt (fun u=>(Y u e q).v a) (C.degreeGateParameterBody τ (Z s) (Y s) h e q |>.v a) s) := by
  intro Z Y
  have hA : ENNReal.ofReal a≤1 := by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal ha.2
  letI : Fact (ENNReal.ofReal a≤1) := ⟨hA⟩
  let B : ℝ := Fintype.card T
  have hB₀ : 0≤B := by dsimp [B]; positivity
  have hB (e : E) : ((C.offers e).card:ℝ)≤B := by
    dsimp [B]
    exact_mod_cast Finset.card_le_univ (C.offers e)
  obtain ⟨K,hK⟩ := degree_gate_depth_map_limit C τ (.ofReal a) hB₀ hB
  have hl (s : ℝ) (e : E) : (Z s e).v a =
      C.degreeGateNormalLog K h e (degreeGateWindowClamp S s) :=
    degree_gate_parameter_native_clamped_log C τ M hM a ha K hK h S hh hS hCut s e
  have hy (s : ℝ) (e : E) (q : T) : (Y s e q).v a =
      degreeGateNormalHit K h e q (degreeGateWindowClamp S s) :=
    degree_gate_parameter_native_clamped_hit C τ M hM a ha K hK h S hh hS hCut s e q
  have hP (e : E) (q : T) : (Y s e q).v a<1 :=
    degree_gate_parameter_clamped_hit_lt_one C τ M hM h S hh hS hCut s e q a
  have hN : degreeGateTime h s∈Set.Ioo (0:ℝ) 1 :=
    degree_gate_normal_time_interval h s hh ⟨hs.1,hs.2.trans hCut⟩
  have hCl := degree_gate_windowClamp_eq (Ioo_subset_Icc_self hs)
  have hAround : ∀ᶠ u in 𝓝 s, degreeGateWindowClamp S u=u :=
    (show ∀ᶠ u in 𝓝 s,u∈Set.Ioo 0 S from Ioo_mem_nhds hs.1 hs.2).mono (fun _ hu=>degree_gate_windowClamp_eq (Ioo_subset_Icc_self hu))
  constructor
  · intro e
    have hD := degree_gate_normalized_log_hasDerivAt C τ (.ofReal a) hB₀ hB K hK h s hh hN e (H e)
    dsimp only at hD
    have hE : C.degreeGateNormalLog K h e=ᶠ[𝓝 s](fun u=>(Z u e).v a) :=
      hAround.mono (fun u hu=>by dsimp only; rw [hl,hu])
    have hEq := degree_gate_parameter_logForce_value C τ (Z s) (Y s) a h ha e hP
    simp_rw [hl,hy,hCl] at hEq
    rw [div_eq_mul_inv,mul_comm (∑ q∈C.offers e,_) h⁻¹] at hEq
    rw [hEq]
    exact hD.congr_of_eventuallyEq hE.symm
  · intro e q hq
    have hD := degree_gate_normalized_hit_hasDerivAt C τ (.ofReal a) hB₀ hB K hK h s hh hN e q
      (H e q hq).1 (H e q hq).2
    dsimp only at hD
    have hE : degreeGateNormalHit K h e q=ᶠ[𝓝 s](fun u=>(Y u e q).v a) :=
      hAround.mono (fun u hu=>by dsimp only; rw [hy,hu])
    have hEq := degree_gate_parameter_body_value C τ (Z s) (Y s) a h ha e q (fun g=>hP g q)
    simp_rw [hl,hy,hCl] at hEq
    rw [hEq]
    exact hD.congr_of_eventuallyEq hE.symm

end
end JSP960.BookPrivateCavity
