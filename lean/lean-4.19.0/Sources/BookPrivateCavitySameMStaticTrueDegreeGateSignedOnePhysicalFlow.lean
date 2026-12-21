module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedOneSourcePhysical
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalOneSemigroup
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedCoupledFlow
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterTimeVectorFlow
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Filter Finset NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Topology Classical BigOperators
noncomputable section

set_option maxHeartbeats 900000 in
theorem degree_gate_physical_fixed_gate_one_flow (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
    (hM : Tendsto ((physicalCatalog g T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (h S a P R B D U : ℝ)
    (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h) (ha : a∈Set.Icc 0 1)
    (hP : 0≤P) (hR : 0≤R) (hB : 0≤B) (hD : 0≤D) :
    let C := physicalCatalog g T hw
    let Z := C.degreeGateParameterClampedLog M h S
    let Y := degreeGateParameterClampedHit M h S
    let A := degreeGatePhysicalC g T hw h
    let α := (3*R*D+9)/h
    let β := 14*B/h
    let γ := 3*B*R/h
    let δ := 12*B/h
    let f := (9*R*U+6*B*R)/h
    let b := 6*B*R/h
    (∀ s∈Icc 0 S,‖exp ℝ ((-s) • A)‖≤P)→
    (∀ e : CutEdge g,((C.offers e).card:ℝ)≤R)→
    (∀ s∈Icc 0 S,∀ e : CutEdge g,e.1∈τ.1.edges→|(Z s e).d a|≤U)→
    (∀ s∈Icc 0 S,∀ i : C.GateMark,(Y s i.1.1 i.1.2).v a≤1/2)→
    (∀ s∈Icc 0 S,∀ i : C.GateMark,
      let f := Real.exp ((C.degreeGateParameterFaceExponent (Z s) (Y s) i.1.1 i.1.2).v a)
      let b := Real.exp ((C.degreeGateParameterBranchExponent (Z s) (Y s) i.1.1 i.1.2).v a)
      |f|≤B ∧ |f-1|≤D ∧ |b|≤B)→
    S*δ≤1/2→P*S*(α+2*β*S*γ)≤1/2→
    ∀ s∈Icc 0 S,(∑ e,|(Z s e).d a|)≤2*P*S*(f+2*β*S*b) := by
  intro C Z Y A α β γ δ f b hOp hRow hSpecial hY hBase hSmall₁ hSmall₂
  let H := degree_gate_physical_catalog_incident g T hw
  let E := degreeGateToOne (E:=CutEdge g)
  let F := degreeGateToOne (E:=C.GateMark)
  let X₀ := C.degreeGateClampedLogVector M h S a 1
  let Y₀ := C.degreeGateClampedHitVector M h S a 1
  let U₀ := C.degreeGateClampedLogRhs M τ h S a 1
  let V₀ := C.degreeGateClampedHitRhs M τ h S a 1
  let AA := degreeGateConjugate E A
  let X := fun s=>E (X₀ s)
  let J := fun s=>F (Y₀ s)
  let U' := fun s=>E (U₀ s+A (X₀ s))
  let V' := fun s=>F (V₀ s)
  have hX₀ := degree_gate_clamped_log_vector_cont C τ M hM h S a hh hS hCut 1
  have hY₀ := degree_gate_clamped_hit_vector_cont C M h S a 1
  have hU₀ := degree_gate_clamped_log_rhs_cont C τ M hM h S a hh hS hCut 1
  have hV₀ := degree_gate_clamped_hit_rhs_cont C τ M hM h S a hh hS hCut 1
  have hX : Continuous X := E.continuous.comp hX₀
  have hJ : Continuous J := F.continuous.comp hY₀
  have hU' : Continuous U' := E.continuous.comp (hU₀.add (A.continuous.comp hX₀))
  have hV' : Continuous V' := F.continuous.comp hV₀
  have hXz : X 0=0 := by
    unfold X X₀
    rw [degree_gate_clamped_log_vector_zero C τ M hM h S a hh hS hCut 1 H ha,map_zero]
  have hJz : J 0=0 := by
    unfold J Y₀
    rw [degree_gate_clamped_hit_vector_zero C τ M hM h S a hh hS hCut 1 H ha,map_zero]
  have hXDer (s : ℝ) (hs : s∈Ioo 0 S) : HasDerivAt X ((-AA) (X s)+U' s) s := by
    have H' := degree_gate_clamped_log_vector_time C τ M hM h S a hh hS hCut 1 H ha s hs
    have H'' := E.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s H'
    have hEq : (-AA) (X s)+U' s=E (U₀ s) := by
      dsimp only [AA,X,U']
      rw [ContinuousLinearMap.neg_apply,degree_gate_conjugate_apply,map_add]
      abel
    rw [hEq]
    exact H''
  have hJDer (s : ℝ) (hs : s∈Ioo 0 S) : HasDerivAt J (V' s) s :=
    F.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
      (degree_gate_clamped_hit_vector_time C τ M hM h S a hh hS hCut 1 H ha s hs)
  have hOp' (s : ℝ) (hs : s∈Icc 0 S) : ‖exp ℝ (s • (-AA))‖≤P := by
    rw [smul_neg,←neg_smul]
    exact (degree_gate_physicalC_one_semigroup g T hw h s).trans (hOp s hs)
  have hExpr (s : ℝ) (hs : s∈Icc 0 S) :
      ‖U' s‖≤α*‖X s‖+β*‖J s‖+f ∧ ‖V' s‖≤γ*‖X s‖+δ*‖J s‖+b := by
    have HX := degree_gate_physical_signed_one_source g T hw τ (Z s) (Y s) a h R B D U
      ha hh hR hB hD hRow (hSpecial s hs) (hY s hs) (hBase s hs)
    simp only [PiLp.norm_eq_of_L1,Real.norm_eq_abs]
    change (∑ e,|(C.degreeGateParameterLogForce τ (Z s) (Y s) h e).d a+A (X₀ s) e|)≤
        α*(∑ e,|(Z s e).d a|)+β*(∑ i : C.GateMark,|(Y s i.1.1 i.1.2).d a|)+f ∧
      (∑ i : C.GateMark,|(C.degreeGateParameterBody τ (Z s) (Y s) h i.1.1 i.1.2).d a|)≤
        γ*(∑ e,|(Z s e).d a|)+δ*(∑ i : C.GateMark,|(Y s i.1.1 i.1.2).d a|)+b
    exact ⟨HX.1.trans_eq (by dsimp [α,β,f]; ring),HX.2.trans_eq (by dsimp [γ,δ,b]; ring)⟩
  have hα : 0≤α := by dsimp [α]; positivity
  have hβ : 0≤β := by dsimp [β]; positivity
  have hγ : 0≤γ := by dsimp [γ]; positivity
  have hδ : 0≤δ := by dsimp [δ]; positivity
  have H' := degree_gate_signed_coupled_flow_bound (-AA) X U' J V' P S α β γ δ f b
    hP hS hβ hγ hX.continuousOn hU'.continuousOn hJ.continuousOn hV'.continuousOn
    hXz hJz hXDer hJDer hOp'
    (fun z y hz hy=>⟨fun s hs=>(hExpr s hs).1.trans (add_le_add_right
      (add_le_add (mul_le_mul_of_nonneg_left (hz s hs) hα) (mul_le_mul_of_nonneg_left (hy s hs) hβ)) _),
      fun s hs=>(hExpr s hs).2.trans (add_le_add_right
      (add_le_add (mul_le_mul_of_nonneg_left (hz s hs) hγ) (mul_le_mul_of_nonneg_left (hy s hs) hδ)) _)⟩)
    hSmall₁ hSmall₂
  intro s hs
  have h := H'.1 s hs
  rw [PiLp.norm_eq_of_L1] at h
  simpa only [Real.norm_eq_abs] using h

end
end JSP960.BookPrivateCavity
