module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostSignedDrift
public import BookPrivateCavitySameMStaticTrueDegreeGateHostUnsignedCurvature
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Set Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 650000 in
theorem degree_gate_actual_raw_from_native_signed (N : ℕ) (g : Graph) (base : Offer)
    (e : Edge) (he : e∈g) (hec : canonicalEdge e.1 e.2=e)
    (heN : e∈physicalCompleteGraph N) (hG : g.Nodup)
    (h B : ℝ) (hh : 0<h) (hB : 0≤B) :
    let H := degreeGateNormHorizon h
    let T := liveProposals (physicalCompleteOffers N) g
    let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
    let C := physicalCatalog g T hw
    let f : CutEdge g := ⟨e,List.mem_toFinset.mpr he⟩
    ∀ (M : CutFace T→C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T))),
    (∀ τ,Tendsto (C.degreeGateParameterContinuousDepth τ) atTop (𝓝 (M τ))) →
    (∀ s ∈ Ioo 0 H,∀ a∈Icc (0:ℝ) 1,
      |∑ τ,(C.degreeGateNativeTapeJet τ (M τ) f (degreeGateTime h s)).dd a|≤Real.exp (-s)*B) →
    |degreeGatePhysicalRawDrift N g base e|≤Real.exp (-H)*B/2 := by
  intro H T hw C f M hM hBound
  have hH : 0<H := by
    unfold H degreeGateNormHorizon
    exact div_pos (Real.log_pos (by linarith)) (by norm_num)
  have he' : e∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈g) :=
    mem_filter.mpr ⟨List.mem_toFinset.mpr heN,he⟩
  apply degree_gate_physical_signed_curvature_raw_bound N g base e he' hG _ (by positivity)
  intro a ha
  let F := fun s=>∑ τ,(C.degreeGateNativeTapeJet τ (M τ) f (degreeGateTime h s)).dd a
  have hF : Continuous F := by
    apply continuous_finset_sum
    intro τ _
    exact (degree_gate_native_tape_jet_joint C τ (M τ) f).2.2.1.comp
      (continuous_const.prodMk (by fun_prop))
  have hClosed : IsClosed {s | |F s|≤Real.exp (-s)*B} :=
    isClosed_le hF.abs (Real.continuous_exp.comp continuous_id.neg |>.mul continuous_const)
  have hLast : H∈closure (Ioo 0 H) := by rw [closure_Ioo hH.ne]; exact ⟨hH.le,le_rfl⟩
  have hFH := closure_minimal (fun s hs=>hBound s hs a ha) hClosed hLast
  change |F H|≤Real.exp (-H)*B at hFH
  have hPoint (τ : CutFace T) : degreeGateNativeRootCurvLimit N g e τ.1 base a =
      (C.degreeGateNativeTapeJet τ (M τ) f 1).dd a := by
    have hc : canonicalEdge e.1 e.2∈g := by rwa [hec]
    have hE := degree_gate_native_tape_jet_is_physical_curvature N e.1 e.2 g base hc τ (M τ) (hM τ) ha
    have hf : (⟨canonicalEdge e.1 e.2,List.mem_toFinset.mpr hc⟩ : CutEdge g)=f := Subtype.ext hec
    change degreeGateNativeRootCurvLimit N g (canonicalEdge e.1 e.2) τ.1 base a =
      (C.degreeGateNativeTapeJet τ (M τ) ⟨canonicalEdge e.1 e.2,List.mem_toFinset.mpr hc⟩ 1).dd a at hE
    rwa [hf,hec] at hE
  have hSum : (∑ t∈T,degreeGateNativeRootCurvLimit N g e t base a)=F H := by
    unfold F H
    rw [degree_gate_normal_time_final h hh]
    simp_rw [←hPoint]
    rw [univ_eq_attach,sum_attach T (fun t=>degreeGateNativeRootCurvLimit N g e t base a)]
  rw [hSum]
  exact hFH

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
