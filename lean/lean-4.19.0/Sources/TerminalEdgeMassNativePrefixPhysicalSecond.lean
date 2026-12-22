module

public import TerminalEdgeMassNativePrefixPhysicalAggregate
public import TerminalEdgeMassNativePrefixAggregateSecond
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedRootEquivalence
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators Topology ENNReal
noncomputable section

def degreeGateLiftCutJet (g : Graph) (Z : CutEdge g→DegreeGateParameterJet) (e : Edge) :
    DegreeGateParameterJet :=
  if he : e∈g.toFinset then Z ⟨e,he⟩ else DegreeGateParameterJet.const 0

def degreeGateLiftFaceJet (g : Graph) (T : Finset Offer)
    (Y : CutEdge g→CutFace T→DegreeGateParameterJet) (e : Edge) (q : Offer) : DegreeGateParameterJet :=
  degreeGateLiftCutJet g (fun i=>if hq : q∈T then Y i ⟨q,hq⟩ else DegreeGateParameterJet.const 0) e

set_option maxHeartbeats 1800000 in
theorem degree_gate_physical_aggregate_tape_second_integral (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
    (hM : Tendsto ((physicalCatalog g T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (h S : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h)
    (t a : ℝ) (ht : t∈Icc 0 S) (ha : a∈Icc (0:ℝ) 1) :
    let C := physicalCatalog g T hw
    let Z (s : ℝ) := degreeGateLiftCutJet g (C.degreeGateParameterClampedLog M h S s)
    let Y (s : ℝ) := degreeGateLiftFaceJet g T (degreeGateParameterClampedHit M h S s)
    (∑ e : CutEdge g,(C.degreeGateNativeTapeJet τ M e (degreeGateTime h t)).dd a)=
      ∫ s in (0:ℝ)..t,(degreeGateAggregateFaceFlowJet T τ.val h s (Z s) (Y s)).dd a := by
  intro C Z Y
  have hW := degree_gate_parameter_clamped_wellFormed C τ M hM h S hh hS hCut
  have hZj (e : Edge) : DegreeGateParameterJet.JointContinuous (fun s=>Z s e) := by
    by_cases he : e∈g.toFinset
    · simpa only [Z,degreeGateLiftCutJet,dite_eq_left he] using
        degree_gate_parameter_clamped_log_joint C τ M hM h S hh hS hCut ⟨e,he⟩
    · simp only [Z,degreeGateLiftCutJet,dite_eq_right he]
      apply DegreeGateParameterJet.const_joint
      exact ⟨continuous_const,continuous_const,continuous_const,continuous_const⟩
  have hYj (e : Edge) (q : Offer) : DegreeGateParameterJet.JointContinuous (fun s=>Y s e q) := by
    by_cases he : e∈g.toFinset <;> by_cases hq : q∈T
    · simpa only [Y,degreeGateLiftFaceJet,degreeGateLiftCutJet,dite_eq_left he,dite_eq_left hq] using
        degree_gate_parameter_clamped_hit_joint M h S (⟨e,he⟩ : CutEdge g) (⟨q,hq⟩ : CutFace T)
    all_goals
      simp [Y,degreeGateLiftFaceJet,degreeGateLiftCutJet, *]
      apply DegreeGateParameterJet.const_joint
      exact ⟨continuous_const,continuous_const,continuous_const,continuous_const⟩
  have hZw (s : ℝ) (_ : s∈Icc 0 S) (e : Edge) : (Z s e).WellFormed (Ioo (0:ℝ) 1) := by
    by_cases he : e∈g.toFinset
    · simpa only [Z,degreeGateLiftCutJet,dite_eq_left he] using hW.2 s (⟨e,he⟩ : CutEdge g)
    · simp only [Z,degreeGateLiftCutJet,dite_eq_right he]
      exact DegreeGateParameterJet.const_wellFormed _ _
  have hYw (s : ℝ) (_ : s∈Icc 0 S) (e : Edge) (q : Offer) :
      (Y s e q).WellFormed (Ioo (0:ℝ) 1) := by
    by_cases he : e∈g.toFinset <;> by_cases hq : q∈T
    · simpa only [Y,degreeGateLiftFaceJet,degreeGateLiftCutJet,dite_eq_left he,dite_eq_left hq] using
        hW.1 s (⟨e,he⟩ : CutEdge g) (⟨q,hq⟩ : CutFace T)
    all_goals
      simp [Y,degreeGateLiftFaceJet,degreeGateLiftCutJet, *]
      exact DegreeGateParameterJet.const_wellFormed _ _
  have hY₁ (s : ℝ) (e : Edge) (q : Offer) (b : ℝ) : (Y s e q).v b<1 := by
    by_cases he : e∈g.toFinset <;> by_cases hq : q∈T
    · simpa only [Y,degreeGateLiftFaceJet,degreeGateLiftCutJet,dite_eq_left he,dite_eq_left hq] using
        degree_gate_parameter_clamped_hit_lt_one C τ M hM h S hh hS hCut s ⟨e,he⟩ ⟨q,hq⟩ b
    all_goals
      simp [Y,degreeGateLiftFaceJet,degreeGateLiftCutJet,DegreeGateParameterJet.const, *]
  have h0 (e : Edge) (he : e∈g.toFinset) (b : ℝ) (hb : b∈Icc (0:ℝ) 1) : (Z 0 e).v b=0 := by
    simpa only [Z,degreeGateLiftCutJet,dite_eq_left he] using
      (degree_gate_parameter_clamped_initial C τ M hM b hb h S hS).2 ⟨e,he⟩
  have hLZ (s b : ℝ) (e : Edge) : (Z s e).v b =
      degreeGateLiftCutEdge g (fun i=>(C.degreeGateParameterClampedLog M h S s i).v b) e := by
    by_cases he : e∈g.toFinset <;>
      simp [Z,degreeGateLiftCutJet,degreeGateLiftCutEdge,he,DegreeGateParameterJet.const]
  have hLY (s b : ℝ) (e : Edge) (q : Offer) : (Y s e q).v b =
      degreeGateLiftCutFace g T (fun i q=>(degreeGateParameterClampedHit M h S s i q).v b) e q := by
    by_cases he : e∈g.toFinset <;> by_cases hq : q∈T <;>
      simp [Y,degreeGateLiftFaceJet,degreeGateLiftCutJet,degreeGateLiftCutFace,degreeGateLiftCutEdge,
        he,hq,DegreeGateParameterJet.const]
  have H := degree_gate_gated_aggregate_root_second_integral g.toFinset T τ.val h S Z Y hZj hYj hZw
    hYw hY₁ h0 (fun b hb s hs=>by
      simp_rw [hLZ,hLY]
      exact degree_gate_physical_gated_survival_value_flow g T hw τ M hM b hb h S hh hS hCut s hs)
    t a ht ha
  refine Eq.trans ?_ H
  let f (e : Edge) :=
    (degreeGateSignedRootJet (degreeGateAggregateRootMark τ.val e) t (Z t e)).dd a
  have hE (e : CutEdge g) :
      (C.degreeGateNativeTapeJet τ M e (degreeGateTime h t)).dd a=f e.val := by
    have hEq : (if τ∈C.offers e then (1:ℝ) else 0)=degreeGateAggregateRootMark τ.val e.val := by
      have hP : τ∈C.offers e↔e.val∈τ.val.edges :=
        (mem_physicalCatalog g T hw τ e).trans mem_faceEdges
      unfold degreeGateAggregateRootMark
      by_cases he : τ∈C.offers e
      · rw [ite_eq_left he,ite_eq_left (hP.mp he)]
      · rw [ite_eq_right he,ite_eq_right (fun h=>he (hP.mpr h))]
    have hN := (degree_gate_native_tape_jet_is_normalized_exp C τ M hM e h S t hh hS hCut ht).2.2.1 ha
    simpa only [f,hEq,Z,degreeGateLiftCutJet,dite_eq_left e.property] using hN
  simp_rw [hE]
  rw [univ_eq_attach,sum_attach g.toFinset f]

#print axioms degree_gate_physical_aggregate_tape_second_integral

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
