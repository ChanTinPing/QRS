module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFirstPhysicalSource
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterTimeVectorFlow
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedCoupledFlow
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset Filter NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical ENNReal Topology BigOperators
noncomputable section

set_option maxHeartbeats 600000 in
theorem degree_gate_signed_physical_first_ordinary (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
    (hM : Tendsto ((physicalCatalog g T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (a h S P B D G : ℝ) (ha : a∈Icc (0:ℝ) 1) (hh : 0<h) (hS : 0≤S)
    (hCut : S<degreeGateNormHorizon h) (hP : 0≤P) (hB : 0≤B) (hD : 0≤D) (hG : 0≤G) :
    let C := physicalCatalog g T hw
    let H := degree_gate_physical_catalog_incident g T hw
    let A := (C.degreeGateIncidence H).transition h
    let Z := C.degreeGateParameterClampedLog M h S
    let Y := degreeGateParameterClampedHit M h S
    let α := 2*(G*D+3/h)
    let β := 6*B*G
    let γ := 2*B/h
    let δ := 4*B/h
    let f := 3*B/h
    let z := B/h
    let U := 2*P*S*(f+2*β*S*z)
    (∀ s∈Icc 0 S,‖exp ℝ ((-s) • A)‖≤P)→
    (∀ e,((C.offers e).card:ℝ)/h≤G)→
    (∀ s∈Icc 0 S,∀ e q,q∈C.offers e→(Y s e q).v a≤1/2)→
    (∀ s∈Icc 0 S,∀ e q,q∈C.offers e→
      |Real.exp ((C.degreeGateParameterFaceExponent (Z s) (Y s) e q).v a)|≤B ∧
      |Real.exp ((C.degreeGateParameterFaceExponent (Z s) (Y s) e q).v a)-1|≤D ∧
      |Real.exp ((C.degreeGateParameterBranchExponent (Z s) (Y s) e q).v a)|≤B)→
    S*δ≤1/2→P*S*(α+2*β*S*γ)≤1/2→
    (∀ s∈Icc 0 S,∀ e,|(Z s e).d a|≤U) ∧
      (∀ s∈Icc 0 S,∀ e q,q∈C.offers e→|(Y s e q).d a|≤2*S*(γ*U+z)) := by
  intro C H A Z Y α β γ δ f z U hOp hCount hHalf hBaseline hSmY hSmZ
  let E₁ := C.degreeGateClampedLogVector M h S a 1
  let I₁ := C.degreeGateClampedHitVector M h S a 1
  let D₁ := C.degreeGateClampedLogRhs M τ h S a 1
  let J₁ := C.degreeGateClampedHitRhs M τ h S a 1
  let R₁ : ℝ→CutEdge g→ℝ := fun s=>D₁ s+A (E₁ s)
  have hD₁ : Continuous D₁ := degree_gate_clamped_log_rhs_cont C τ M hM h S a hh hS hCut 1
  have hJ₁ : Continuous J₁ := degree_gate_clamped_hit_rhs_cont C τ M hM h S a hh hS hCut 1
  have hE₁ : Continuous E₁ := degree_gate_clamped_log_vector_cont C τ M hM h S a hh hS hCut 1
  have hI₁ : Continuous I₁ := degree_gate_clamped_hit_vector_cont C M h S a 1
  have hE₀ : E₁ 0=0 := degree_gate_clamped_log_vector_zero C τ M hM h S a hh hS hCut 1 H ha
  have hI₀ : I₁ 0=0 := degree_gate_clamped_hit_vector_zero C τ M hM h S a hh hS hCut 1 H ha
  have hDE (s : ℝ) (hs : s∈Set.Ioo 0 S) : HasDerivAt E₁ ((-A) (E₁ s)+R₁ s) s := by
    have hd := degree_gate_clamped_log_vector_time C τ M hM h S a hh hS hCut 1 H ha s hs
    have h : ((-A) (E₁ s)+R₁ s)=D₁ s := by simp only [R₁,ContinuousLinearMap.neg_apply]; abel
    rw [h]
    exact hd
  have hDI (s : ℝ) (hs : s∈Set.Ioo 0 S) : HasDerivAt I₁ (J₁ s) s :=
    degree_gate_clamped_hit_vector_time C τ M hM h S a hh hS hCut 1 H ha s hs
  have hR₁ : Continuous R₁ := hD₁.add (A.continuous.comp hE₁)
  have hSource (X W : ℝ) (hX : ∀ s∈Icc 0 S,‖E₁ s‖≤X)
      (hW : ∀ s∈Icc 0 S,‖I₁ s‖≤W) :
      (∀ s∈Icc 0 S,‖R₁ s‖≤α*X+β*W+f) ∧ (∀ s∈Icc 0 S,‖J₁ s‖≤γ*X+δ*W+z) := by
    have hX₀ : 0≤X := (norm_nonneg _).trans (hX 0 ⟨le_rfl,hS⟩)
    have hW₀ : 0≤W := (norm_nonneg _).trans (hW 0 ⟨le_rfl,hS⟩)
    have hZY (s : ℝ) (hs : s∈Icc 0 S) (e : CutEdge g) : |(Z s e).d a|≤X :=
      (norm_le_pi_norm (E₁ s) e).trans (hX s hs)
    have hYY (s : ℝ) (hs : s∈Icc 0 S) (e : CutEdge g) (q : CutFace T) (hq : q∈C.offers e) :
        |(Y s e q).d a|≤W ∧ (Y s e q).v a≤1/2 :=
      ⟨(norm_le_pi_norm (I₁ s) ⟨(e,q),hq⟩).trans (hW s hs),hHalf s hs e q hq⟩
    constructor
    · intro s hs
      apply (pi_norm_le_iff_of_nonneg (by dsimp [α,β,f]; positivity)).mpr
      intro e
      change |D₁ s e+A (E₁ s) e|≤_
      exact degree_gate_physical_first_source_resource g T hw τ (Z s) (Y s)
        a h B D G X W ha hh hB hD hX₀ hW₀ e (hCount e)
        (fun q hq=>⟨(hBaseline s hs e q hq).1,(hBaseline s hs e q hq).2.1⟩) (hZY s hs) (hYY s hs)
    · intro s hs
      apply (pi_norm_le_iff_of_nonneg (by dsimp [γ,δ,z]; positivity)).mpr
      intro i
      exact degree_gate_physical_first_source_hit g T hw τ (Z s) (Y s)
        a h B X W ha hh hB hW₀ i.1.1 i.1.2 i.2 (hBaseline s hs i.1.1 i.1.2 i.2).2.2
        (hZY s hs) (hYY s hs)
  have hFinal := degree_gate_signed_coupled_flow_bound (-A) E₁ R₁ I₁ J₁ P S α β γ δ f z hP hS
    (by dsimp [β]; positivity) (by dsimp [γ]; positivity)
    hE₁.continuousOn hR₁.continuousOn hI₁.continuousOn hJ₁.continuousOn hE₀ hI₀ hDE hDI
    (fun s hs=>by rw [show s • (-A) = (-s) • A by exact (smul_neg s A).trans (neg_smul s A).symm]; exact hOp s hs) hSource hSmY hSmZ
  exact ⟨fun s hs e=>(norm_le_pi_norm (E₁ s) e).trans (hFinal.1 s hs),
    fun s hs e q hq=>(norm_le_pi_norm (I₁ s) ⟨(e,q),hq⟩).trans (hFinal.2 s hs)⟩

end
end JSP960.BookPrivateCavity
