module

public import TerminalEdgeMassNativePrefixGatedODE
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedRootJet
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterLogJoint
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterIntegralFlow
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators Topology
noncomputable section

def degreeGateAggregateRootMark (τ : Offer) (e : Edge) : ℝ := if e∈τ.edges then 1 else 0

def degreeGateAggregateFaceMark (τ q : Offer) : ℝ := if degreeGateFacesOverlap q τ then 1 else 0

def degreeGateAggregateLogJet (Z : Edge→DegreeGateParameterJet)
    (Y : Edge→Offer→DegreeGateParameterJet) (q : Offer) :=
  DegreeGateParameterJet.affineSum 0 q.edges.toFinset (fun e=>(Z e).add (Y e q).logOneSub.neg)

def degreeGateAggregateFaceFlowJet (T : Finset Offer) (τ : Offer) (h s : ℝ)
    (Z : Edge→DegreeGateParameterJet) (Y : Edge→Offer→DegreeGateParameterJet) :=
  (DegreeGateParameterJet.const (-3/h)).mul
    (DegreeGateParameterJet.affineSum 0 T (fun q=>
      degreeGateSignedRootJet (degreeGateAggregateFaceMark τ q) s (degreeGateAggregateLogJet Z Y q)))

def degreeGateAggregateRootChangeJet (R : Finset Edge) (τ : Offer) (s : ℝ)
    (Z : Edge→DegreeGateParameterJet) :=
  DegreeGateParameterJet.affineSum 0 R (fun e=>
    (degreeGateSignedRootJet (degreeGateAggregateRootMark τ e) s (Z e)).add
      (DegreeGateParameterJet.affine 1 (-(degreeGateAggregateRootMark τ e))).neg)

private theorem aggregate_root_jet_joint (k : ℝ) (Z : ℝ→DegreeGateParameterJet)
    (hZ : DegreeGateParameterJet.JointContinuous Z) :
    DegreeGateParameterJet.JointContinuous (fun s=>degreeGateSignedRootJet k s (Z s)) := by
  unfold degreeGateSignedRootJet degreeGateParameterAffineExp
  apply DegreeGateParameterJet.mul_joint
  · unfold DegreeGateParameterJet.JointContinuous DegreeGateParameterJet.const
    exact ⟨by fun_prop,continuous_const,continuous_const,continuous_const⟩
  · apply DegreeGateParameterJet.mul_joint
    · apply DegreeGateParameterJet.const_joint (DegreeGateParameterJet.affine 1 (-k))
      simp only [DegreeGateParameterJet.affine]
      exact ⟨by fun_prop,continuous_const,continuous_const,continuous_const⟩
    · exact DegreeGateParameterJet.exp_joint _ hZ

theorem degree_gate_aggregate_log_jet_value (Z : Edge→DegreeGateParameterJet)
    (Y : Edge→Offer→DegreeGateParameterJet) (q : Offer) (a : ℝ)
    (hY : ∀ e∈q.edges.toFinset,(Y e q).v a<1) :
    Real.exp ((degreeGateAggregateLogJet Z Y q).v a)=
      Real.exp (degreeGateAmbientFaceLog (fun e=>(Z e).v a) q)/
        degreeGateFaceDenom (fun e q=>(Y e q).v a) q := by
  unfold degreeGateAggregateLogJet degreeGateAmbientFaceLog degreeGateFaceDenom
  simp only [DegreeGateParameterJet.affineSum,DegreeGateParameterJet.add,DegreeGateParameterJet.neg,
    DegreeGateParameterJet.logOneSub,zero_add,←sub_eq_add_neg,sum_sub_distrib,Real.exp_sub]
  congr 1
  rw [Real.exp_sum]
  apply prod_congr rfl
  intro e he
  exact Real.exp_log (sub_pos.mpr (hY e he))

theorem degree_gate_gated_root_jet_value (τ : Offer) (e : Edge) (s a : ℝ) (Z : DegreeGateParameterJet) :
    (degreeGateSignedRootJet (degreeGateAggregateRootMark τ e) s Z).v a =
      degreeGateRootAttenuation a τ e*Real.exp (-s+Z.v a) := by
  unfold degreeGateSignedRootJet degreeGateParameterAffineExp degreeGateAggregateRootMark degreeGateRootAttenuation
  simp only [DegreeGateParameterJet.const,DegreeGateParameterJet.mul,DegreeGateParameterJet.affine,
    DegreeGateParameterJet.exp,Real.exp_add]
  split_ifs <;> ring

theorem degree_gate_gated_face_jet_value (τ q : Offer) (s a : ℝ) (Z : DegreeGateParameterJet) :
    (degreeGateSignedRootJet (degreeGateAggregateFaceMark τ q) s Z).v a =
      degreeGateFaceAttenuation a q τ*Real.exp (-s+Z.v a) := by
  unfold degreeGateSignedRootJet degreeGateParameterAffineExp degreeGateAggregateFaceMark degreeGateFaceAttenuation
  simp only [DegreeGateParameterJet.const,DegreeGateParameterJet.mul,DegreeGateParameterJet.affine,
    DegreeGateParameterJet.exp,Real.exp_add]
  split_ifs <;> ring

set_option maxHeartbeats 950000 in
theorem degree_gate_aggregate_face_flow_value (T : Finset Offer) (τ : Offer) (h s a : ℝ)
    (Z : Edge→DegreeGateParameterJet) (Y : Edge→Offer→DegreeGateParameterJet)
    (hY : ∀ q∈T,∀ e∈q.edges.toFinset,(Y e q).v a<1) :
    (degreeGateAggregateFaceFlowJet T τ h s Z Y).v a=
      -(Real.exp (-s)/h)*(3*∑ q∈T,degreeGateFaceAttenuation a q τ*
        (Real.exp (degreeGateAmbientFaceLog (fun e=>(Z e).v a) q)/
          degreeGateFaceDenom (fun e q=>(Y e q).v a) q)) := by
  unfold degreeGateAggregateFaceFlowJet
  simp only [DegreeGateParameterJet.const,DegreeGateParameterJet.mul,DegreeGateParameterJet.affineSum,zero_add]
  simp_rw [degree_gate_gated_face_jet_value,Real.exp_add]
  have hSum : (∑ q∈T,degreeGateFaceAttenuation a q τ*
      (Real.exp (-s)*Real.exp ((degreeGateAggregateLogJet Z Y q).v a))) =
      Real.exp (-s)*∑ q∈T,degreeGateFaceAttenuation a q τ*
        (Real.exp (degreeGateAmbientFaceLog (fun e=>(Z e).v a) q)/
          degreeGateFaceDenom (fun e q=>(Y e q).v a) q) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro q hq
    rw [degree_gate_aggregate_log_jet_value Z Y q a (hY q hq)]
    ring
  rw [hSum]
  ring

set_option maxHeartbeats 1600000 in
theorem degree_gate_gated_aggregate_root_second_integral (R : Finset Edge) (T : Finset Offer)
    (τ : Offer) (h S : ℝ)
    (Z : ℝ→Edge→DegreeGateParameterJet) (Y : ℝ→Edge→Offer→DegreeGateParameterJet)
    (hZJ : ∀ e,DegreeGateParameterJet.JointContinuous (fun s=>Z s e))
    (hYJ : ∀ e q,DegreeGateParameterJet.JointContinuous (fun s=>Y s e q))
    (hZW : ∀ s∈Icc 0 S,∀ e,(Z s e).WellFormed (Ioo (0:ℝ) 1))
    (hYW : ∀ s∈Icc 0 S,∀ e q,(Y s e q).WellFormed (Ioo (0:ℝ) 1))
    (hY₁ : ∀ s e q a,(Y s e q).v a<1)
    (h0 : ∀ e∈R,∀ a∈Icc (0:ℝ) 1,(Z 0 e).v a=0)
    (hFlow : ∀ a∈Icc (0:ℝ) 1,∀ s∈Ioo 0 S,
      HasDerivAt (fun x=>∑ e∈R,degreeGateRootAttenuation a τ e*Real.exp (-x+(Z x e).v a))
        (-(Real.exp (-s)/h)*(3*∑ q∈T,degreeGateFaceAttenuation a q τ*
          (Real.exp (degreeGateAmbientFaceLog (fun e=>(Z s e).v a) q)/
            degreeGateFaceDenom (fun e q=>(Y s e q).v a) q))) s)
    (t a : ℝ) (ht : t∈Icc 0 S) (ha : a∈Icc (0:ℝ) 1) :
    (∑ e∈R,(degreeGateSignedRootJet (degreeGateAggregateRootMark τ e) t (Z t e)).dd a)=
      ∫ s in (0:ℝ)..t,(degreeGateAggregateFaceFlowJet T τ h s (Z s) (Y s)).dd a := by
  let J := fun s=>degreeGateAggregateRootChangeJet R τ s (Z s)
  let F := fun s=>degreeGateAggregateFaceFlowJet T τ h s (Z s) (Y s)
  have hJ : DegreeGateParameterJet.JointContinuous J := by
    unfold J degreeGateAggregateRootChangeJet
    apply DegreeGateParameterJet.affineSum_joint _ _ _ continuous_const
    intro e _
    apply DegreeGateParameterJet.add_joint
    · exact aggregate_root_jet_joint _ _ (hZJ e)
    · apply DegreeGateParameterJet.const_joint (DegreeGateParameterJet.affine 1
        (-(degreeGateAggregateRootMark τ e))).neg
      simp only [DegreeGateParameterJet.affine,DegreeGateParameterJet.neg]
      exact ⟨by fun_prop,continuous_const,continuous_const,continuous_const⟩
  have hF : DegreeGateParameterJet.JointContinuous F := by
    unfold F degreeGateAggregateFaceFlowJet
    apply DegreeGateParameterJet.mul_joint
    · exact DegreeGateParameterJet.const_joint _ ⟨continuous_const,continuous_const,continuous_const,continuous_const⟩
    · apply DegreeGateParameterJet.affineSum_joint _ _ _ continuous_const
      intro q _
      apply aggregate_root_jet_joint
      unfold degreeGateAggregateLogJet
      apply DegreeGateParameterJet.affineSum_joint _ _ _ continuous_const
      intro e _
      apply DegreeGateParameterJet.add_joint _ _ (hZJ e)
      exact DegreeGateParameterJet.neg_joint _
        (DegreeGateParameterJet.logOneSub_joint _ (hYJ e q) (fun a s=>(hY₁ s e q a).ne))
  have hJw (s : ℝ) (hs : s∈Icc 0 S) : (J s).WellFormed (Ioo (0:ℝ) 1) := by
    unfold J degreeGateAggregateRootChangeJet
    apply DegreeGateParameterJet.affineSum_wellFormed
    intro e _
    apply DegreeGateParameterJet.add_wellFormed
    · exact degree_gate_signed_root_jet_wellFormed _ _ _ _ (hZW s hs e)
    · exact DegreeGateParameterJet.neg_wellFormed _ _ (DegreeGateParameterJet.affine_wellFormed _ _ _)
  have hFw (s : ℝ) (hs : s∈Icc 0 S) : (F s).WellFormed (Ioo (0:ℝ) 1) := by
    unfold F degreeGateAggregateFaceFlowJet
    apply DegreeGateParameterJet.mul_wellFormed _ _ _ (DegreeGateParameterJet.const_wellFormed _ _)
    apply DegreeGateParameterJet.affineSum_wellFormed
    intro q _
    apply degree_gate_signed_root_jet_wellFormed
    unfold degreeGateAggregateLogJet
    apply DegreeGateParameterJet.affineSum_wellFormed
    intro e _
    apply DegreeGateParameterJet.add_wellFormed _ _ _ (hZW s hs e)
    exact DegreeGateParameterJet.neg_wellFormed _ _
      (DegreeGateParameterJet.logOneSub_wellFormed _ _ (hYW s hs e q)
        (fun a _=>hY₁ s e q a))
  have hJV (s a : ℝ) : (J s).v a=(∑ e∈R,degreeGateRootAttenuation a τ e*Real.exp (-s+(Z s e).v a))-
      ∑ e∈R,degreeGateRootAttenuation a τ e := by
    unfold J degreeGateAggregateRootChangeJet
    simp only [DegreeGateParameterJet.affineSum,DegreeGateParameterJet.add,DegreeGateParameterJet.neg,
      DegreeGateParameterJet.affine,zero_add,←sub_eq_add_neg,sum_sub_distrib,degree_gate_gated_root_jet_value]
    congr 1
    apply sum_congr rfl
    intro e he
    unfold degreeGateAggregateRootMark degreeGateRootAttenuation
    split_ifs <;> ring
  have hInit (a : ℝ) (ha : a∈Icc (0:ℝ) 1) : (J 0).v a=0 := by
    rw [hJV]
    refine sub_eq_zero.mpr (sum_congr rfl (fun e he=>?_))
    rw [h0 e he a ha]
    simp
  have hD (a : ℝ) (ha : a∈Icc (0:ℝ) 1) (s : ℝ) (hs : s∈Ioo 0 S) :
      HasDerivAt (fun u=>(J u).v a) ((F s).v a) s := by
    simp_rw [hJV]
    unfold F
    rw [degree_gate_aggregate_face_flow_value T τ h s a (Z s) (Y s) (fun q _ e _=>hY₁ s e q a)]
    exact (hFlow a ha s hs).sub_const _
  have hH := (degree_gate_parameter_integral_flow J F S hJ hF hJw hFw hInit hD t ht).2.2.1 ha
  simpa only [J,F,degreeGateAggregateRootChangeJet,DegreeGateParameterJet.affineSum,
    DegreeGateParameterJet.add,DegreeGateParameterJet.neg,DegreeGateParameterJet.affine,
    neg_zero,add_zero,DegreeGateParameterJet.integral] using hH

#print axioms degree_gate_gated_aggregate_root_second_integral

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
