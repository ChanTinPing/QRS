module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostRawCalibrated
public import BookPrivateCavitySameMStaticTrueDegreeGateHostRawUnsignedWindow
public import BookPrivateCavitySameMStaticTrueDegreeGateHostInverseRootModel
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Set Filter NormedSpace JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 2600000 in
theorem degree_gate_native_unsigned_from_physical_profiles (N : ℕ) (g : Graph) (base : Offer)
    (e : Edge) (he : e∈g) (hec : canonicalEdge e.1 e.2=e)
    (heN : e∈physicalCompleteGraph N) (hG : g.Nodup)
    (h P B : ℝ) (hh : 0<h) (hP : 0≤P) (hB : 0≤B) :
    let H := degreeGateNormHorizon h
    let T := liveProposals (physicalCompleteOffers N) g
    let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
    let C := physicalCatalog g T hw
    let f : CutEdge g := ⟨e,List.mem_toFinset.mpr he⟩
    ∀ (M : CutFace T→C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T))),
    (∀ τ,Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 (M τ))) →
    (((C.offers f).card:ℝ)≤2*h) →
    (∀ s ∈ Set.Ioo 0 H,∀ a∈Set.Icc (0:ℝ) 1,
      let Z := fun τ=>C.degreeGateParameterClampedLog (M τ) h s s f
      (∀ τ,Real.exp ((Z τ).v a)≤Real.exp 1 ∧ |(Z τ).d a|≤P/h) ∧
      (∑ τ,|(Z τ).d a|)≤P*h ∧ (∑ τ,|(Z τ).dd a|)≤B) →
    |degreeGatePhysicalRawDrift N g base e|≤ (√h)⁻¹*(Real.exp 1*(B+P^2+4*P))/2 := by
  intro H T hw C f M hM hRows hJets
  let W := Real.exp 1*(B+P^2+4*P)
  have hW : 0≤W := by dsimp [W]; positivity
  have Hraw := degree_gate_actual_raw_from_native_signed N g base e he hec heN hG h W hh hW M hM
  have hCut : (∑ τ : CutFace T, if τ∈C.offers f then (1:ℝ) else 0)≤2*h := by
    have hSet : (univ.filter (fun τ : CutFace T=>τ∈C.offers f))=C.offers f := by ext τ; simp
    rw [←sum_filter,hSet,sum_const,nsmul_eq_mul,mul_one]
    exact hRows
  have hRaw := Hraw (by
    intro s hs a ha
    have hF (a : ℝ) (ha : a∈Set.Icc (0:ℝ) 1) := hJets s hs a ha
    have hBound := degree_gate_native_tape_unsigned_window C M hM f h s (Real.exp 1) (P/h) (P*h) B (2*h)
      hh hs (Real.exp_nonneg _) (by positivity) (fun τ a ha=>(hF a ha).1 τ |>.1)
      (fun τ a ha=>(hF a ha).1 τ |>.2) (fun a ha=>(hF a ha).2) hCut a ha
    refine hBound.trans_eq ?_
    dsimp [W]
    have hEq : P/h*(P*h)=P^2 := by field_simp; ring
    have hEq' : 2*(P/h)*(2*h)=4*P := by field_simp; ring
    rw [hEq,hEq'])
  have hq : Real.exp (-H)=degreeGateModelQ h 1 := by
    unfold H degreeGateNormHorizon degreeGateModelQ
    rw [mul_one]
  have hq' : Real.exp (-H)≤(√h)⁻¹ := by rw [hq]; exact degree_gate_model_q_le_inverse_sqrt hh
  exact hRaw.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hq' hW) (by norm_num))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
