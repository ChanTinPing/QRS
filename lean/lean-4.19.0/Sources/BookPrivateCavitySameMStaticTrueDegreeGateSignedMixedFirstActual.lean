module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedFirstPhysical
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterTimeVectorFlow
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedDeriv
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset Filter NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 650000 in
theorem degree_gate_signed_physical_first_mixed (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q)
    (M : CutFace T→C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
    (hM : ∀ τ,Tendsto ((physicalCatalog g T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 (M τ)))
    (a h S P B D G m n : ℝ) (ha : a∈Icc (0:ℝ) 1) (hh : 0<h) (hS : 0≤S)
    (hCut : S<degreeGateNormHorizon h) (hP : 0≤P) (hB : 0≤B) (hD : 0≤D) (hG : 0≤G)
    (hm : 0≤m) (hn : 0≤n) :
    let C := physicalCatalog g T hw
    let H := degree_gate_physical_catalog_incident g T hw
    let A := (C.degreeGateIncidence H).transition h
    let Z := fun τ=>C.degreeGateParameterClampedLog (M τ) h S
    let Y := fun τ=>degreeGateParameterClampedHit (M τ) h S
    let K := 2*G*h
    let α := 2*G*D
    let β := 6*B*G
    let γ := 2*B/h
    let δ := 4*B/h
    let f := G*(2*m*a*B*K+B*K)
    let z := B*K/h
    let U := 2*P*S*(f+2*β*S*z)
    (∀ s∈Icc 0 S,‖exp ℝ ((-s) • A)‖≤P)→
    (∀ e,((C.offers e).card:ℝ)/h≤G)→
    (∀ s∈Icc 0 S,∀ τ e q,q∈C.offers e→(Y τ s e q).v a≤1/2)→
    (∀ s∈Icc 0 S,∀ τ e q,q∈C.offers e→
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ s) (Y τ s) e q).v a)|≤B ∧
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ s) (Y τ s) e q).v a)-1|≤D ∧
      |Real.exp ((C.degreeGateParameterBranchExponent (Z τ s) (Y τ s) e q).v a)|≤B)→
    (∀ s∈Icc 0 S,∀ τ e,|(Z τ s e).d a|≤m)→
    (∀ s∈Icc 0 S,∀ τ e q,q∈C.offers e→|(Y τ s e q).d a|≤n)→
    S*δ≤1/2→P*S*(α+2*β*S*γ)≤1/2→
    (∀ s∈Icc 0 S,∀ e,(∑ τ,|(Z τ s e).d a|)≤U) ∧
      (∀ s∈Icc 0 S,∀ e q,q∈C.offers e→(∑ τ,|(Y τ s e q).d a|)≤2*S*(γ*U+z)) := by
  intro C H A Z Y K α β γ δ f z U hOp hCount hHalf hBase hOrdZ hOrdY hSmY hSmZ
  have ha₀ : 0≤a := ha.1
  let E₁ := fun τ=>C.degreeGateClampedLogVector (M τ) h S a 1
  let I₁ := fun τ=>C.degreeGateClampedHitVector (M τ) h S a 1
  let D₁ := fun τ=>C.degreeGateClampedLogRhs (M τ) τ h S a 1
  let J₁ := fun τ=>C.degreeGateClampedHitRhs (M τ) τ h S a 1
  let R₁ : ℝ→CutEdge g→CutFace T→ℝ := fun s e τ=>D₁ τ s e+A (E₁ τ s) e
  let E₂ := fun s e τ=>E₁ τ s e
  let I₂ := fun s i τ=>I₁ τ s i
  let J₂ := fun s i τ=>J₁ τ s i
  have hD₁ (τ) : Continuous (D₁ τ) := degree_gate_clamped_log_rhs_cont C τ (M τ) (hM τ) h S a hh hS hCut 1
  have hJ₁ (τ) : Continuous (J₁ τ) := degree_gate_clamped_hit_rhs_cont C τ (M τ) (hM τ) h S a hh hS hCut 1
  have hE₁ (τ) : Continuous (E₁ τ) := degree_gate_clamped_log_vector_cont C τ (M τ) (hM τ) h S a hh hS hCut 1
  have hI₁ (τ) : Continuous (I₁ τ) := degree_gate_clamped_hit_vector_cont C (M τ) h S a 1
  have hE₀ : E₂ 0=0 := by
    funext e τ
    exact congrFun (degree_gate_clamped_log_vector_zero C τ (M τ) (hM τ) h S a hh hS hCut 1 H ha) e
  have hI₀ : I₂ 0=0 := by
    funext i τ
    exact congrFun (degree_gate_clamped_hit_vector_zero C τ (M τ) (hM τ) h S a hh hS hCut 1 H ha) i
  have hDE (s : ℝ) (hs : s∈Set.Ioo 0 S) (e : CutEdge g) (τ : CutFace T) :
      HasDerivAt (fun u=>E₂ u e τ) ((-A) (fun j=>E₂ s j τ) e+R₁ s e τ) s := by
    have heq : (-A) (fun j=>E₂ s j τ) e+R₁ s e τ=D₁ τ s e := by
      change (-A) (E₁ τ s) e+(D₁ τ s e+A (E₁ τ s) e)=D₁ τ s e
      have hneg : (-A) (E₁ τ s) e = -(A (E₁ τ s) e) :=
        congrFun (ContinuousLinearMap.neg_apply A (E₁ τ s)) e
      rw [hneg]
      abel
    rw [heq]
    exact (hasDerivAt_pi.mp (degree_gate_clamped_log_vector_time C τ (M τ) (hM τ) h S a hh hS hCut 1 H ha s hs)) e
  have hDI (s : ℝ) (hs : s∈Set.Ioo 0 S) (i) (τ : CutFace T) :
      HasDerivAt (fun u=>I₂ u i τ) (J₂ s i τ) s :=
    (hasDerivAt_pi.mp (degree_gate_clamped_hit_vector_time C τ (M τ) (hM τ) h S a hh hS hCut 1 H ha s hs)) i
  have hR₁ (τ : CutFace T) : Continuous (fun s e=>R₁ s e τ) := (hD₁ τ).add (A.continuous.comp (hE₁ τ))
  have hSrc (X W : ℝ) (hX : ∀ s∈Icc 0 S,‖degreeGateMix (E₂ s)‖≤X)
      (hW : ∀ s∈Icc 0 S,‖degreeGateMix (I₂ s)‖≤W) :
      (∀ s∈Icc 0 S,‖degreeGateMix (R₁ s)‖≤α*X+β*W+f) ∧
      (∀ s∈Icc 0 S,‖degreeGateMix (J₂ s)‖≤γ*X+δ*W+z) := by
    have hX₀ : 0≤X := (norm_nonneg _).trans (hX 0 ⟨le_rfl,hS⟩)
    have hW₀ : 0≤W := (norm_nonneg _).trans (hW 0 ⟨le_rfl,hS⟩)
    have hStep (s : ℝ) (hs : s∈Icc 0 S) :=
      degree_gate_physical_mixed_first_source g T hw (fun τ=>Z τ s) (fun τ=>Y τ s)
        a h B D G K X W m n ha hh hB hD hG (by dsimp [K]; positivity) hX₀ hW₀ hm hn le_rfl
        hCount (hBase s hs) ((degree_gate_mix_norm_le _ _ hX₀).mp (hX s hs)) (hOrdZ s hs)
        (fun e q hq=>⟨(degree_gate_mix_norm_le _ _ hW₀).mp (hW s hs) ⟨(e,q),hq⟩,
          fun τ=>⟨hOrdY s hs τ e q hq,hHalf s hs τ e q hq⟩⟩)
    constructor
    · intro s hs
      apply (degree_gate_mix_norm_le _ _ (by dsimp [α,β,f,K]; positivity)).mpr
      intro e
      exact ((hStep s hs).1 e).trans_eq (by dsimp [α,β,f]; ring)
    · intro s hs
      apply (degree_gate_mix_norm_le _ _ (by dsimp [γ,δ,z,K]; positivity)).mpr
      intro i
      exact ((hStep s hs).2 i.1.1 i.1.2 i.2).trans_eq (by dsimp [γ,δ,z]; ring)
  have hFinal := degree_gate_mixed_operator_coordinate_solve (-A) E₂ R₁ I₂ J₂ P S α β γ δ f z hP hS
    (by dsimp [β]; positivity) (by dsimp [γ]; positivity)
    (fun e τ=>((continuous_apply e).comp (hE₁ τ)).continuousOn)
    (fun i τ=>((continuous_apply i).comp (hI₁ τ)).continuousOn)
    (fun e τ=>((continuous_apply e).comp (hR₁ τ)).continuousOn)
    (fun i τ=>((continuous_apply i).comp (hJ₁ τ)).continuousOn) hE₀ hI₀ hDE hDI
    (fun s hs=>by rw [show s • (-A) = (-s) • A by exact (smul_neg s A).trans (neg_smul s A).symm]; exact hOp s hs)
    hSrc hSmY hSmZ
  have hU : 0≤U := by dsimp [U,f,β,z,K]; positivity
  have hV : 0≤2*S*(γ*U+z) := by dsimp [γ,z,K]; positivity
  exact ⟨fun s hs e=>(degree_gate_mix_norm_le _ _ hU).mp (hFinal.1 s hs) e,
    fun s hs e q hq=>(degree_gate_mix_norm_le _ _ hV).mp (hFinal.2 s hs) ⟨(e,q),hq⟩⟩

end
end JSP960.BookPrivateCavity
