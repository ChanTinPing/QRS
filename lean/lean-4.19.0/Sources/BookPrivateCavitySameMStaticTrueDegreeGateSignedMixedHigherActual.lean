module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedHigherPhysical
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterTimeVectorFlow
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedDeriv
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset Filter NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 650000 in
theorem degree_gate_signed_physical_second_mixed (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q)
    (M : CutFace T→C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
    (hM : ∀ τ,Tendsto ((physicalCatalog g T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 (M τ)))
    (a h S P B D G m₁ n₁ m₂ n₂ M₁ N₁ : ℝ) (ha : a∈Icc (0:ℝ) 1) (hh : 0<h) (hS : 0≤S)
    (hCut : S<degreeGateNormHorizon h) (hP : 0≤P) (hB : 0≤B) (hD : 0≤D) (hG : 0≤G)
    (hm₁ : 0≤m₁) (hn₁ : 0≤n₁) (hm₂ : 0≤m₂) (hn₂ : 0≤n₂)
    (hM₁ : 0≤M₁) (hN₁ : 0≤N₁) :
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
    let f := G*(2*m₂*a*B*K+B*(12*n₁*N₁+((2*m₁+6*n₁)*(2*M₁+6*N₁)+2*(2*m₁+6*n₁)*K)))
    let z := (B/h)*(8*n₁*N₁+(2*m₁+4*n₁)*(2*M₁+4*N₁)+2*(2*m₁+4*n₁)*K)
    let U := 2*P*S*(f+2*β*S*z)
    (∀ s∈Icc 0 S,‖exp ℝ ((-s) • A)‖≤P)→
    (∀ e,((C.offers e).card:ℝ)/h≤G)→
    (∀ s∈Icc 0 S,∀ τ e q,q∈C.offers e→(Y τ s e q).v a≤1/2)→
    (∀ s∈Icc 0 S,∀ τ e q,q∈C.offers e→
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ s) (Y τ s) e q).v a)|≤B ∧
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ s) (Y τ s) e q).v a)-1|≤D ∧
      |Real.exp ((C.degreeGateParameterBranchExponent (Z τ s) (Y τ s) e q).v a)|≤B)→
    (∀ s∈Icc 0 S,∀ τ e,|(Z τ s e).d a|≤m₁ ∧ |(Z τ s e).dd a|≤m₂)→
    (∀ s∈Icc 0 S,∀ τ e q,q∈C.offers e→|(Y τ s e q).d a|≤n₁ ∧ |(Y τ s e q).dd a|≤n₂)→
    (∀ s∈Icc 0 S,∀ e,(∑ τ,|(Z τ s e).d a|)≤M₁)→
    (∀ s∈Icc 0 S,∀ e q,q∈C.offers e→(∑ τ,|(Y τ s e q).d a|)≤N₁)→
    S*δ≤1/2→P*S*(α+2*β*S*γ)≤1/2→
    (∀ s∈Icc 0 S,∀ e,(∑ τ,|(Z τ s e).dd a|)≤U) ∧
      (∀ s∈Icc 0 S,∀ e q,q∈C.offers e→(∑ τ,|(Y τ s e q).dd a|)≤2*S*(γ*U+z)) := by
  intro C H A Z Y K α β γ δ f z U hOp hCount hHalf hBase hOrdZ hOrdY hMixZ hMixY hSmY hSmZ
  have ha₀ : 0≤a := ha.1
  let E₁ := fun τ=>C.degreeGateClampedLogVector (M τ) h S a 2
  let I₁ := fun τ=>C.degreeGateClampedHitVector (M τ) h S a 2
  let D₁ := fun τ=>C.degreeGateClampedLogRhs (M τ) τ h S a 2
  let J₁ := fun τ=>C.degreeGateClampedHitRhs (M τ) τ h S a 2
  let R₁ : ℝ→CutEdge g→CutFace T→ℝ := fun s e τ=>D₁ τ s e+A (E₁ τ s) e
  let E₂ := fun s e τ=>E₁ τ s e
  let I₂ := fun s i τ=>I₁ τ s i
  let J₂ := fun s i τ=>J₁ τ s i
  have hD₁ (τ) : Continuous (D₁ τ) := degree_gate_clamped_log_rhs_cont C τ (M τ) (hM τ) h S a hh hS hCut 2
  have hJ₁ (τ) : Continuous (J₁ τ) := degree_gate_clamped_hit_rhs_cont C τ (M τ) (hM τ) h S a hh hS hCut 2
  have hE₁ (τ) : Continuous (E₁ τ) := degree_gate_clamped_log_vector_cont C τ (M τ) (hM τ) h S a hh hS hCut 2
  have hI₁ (τ) : Continuous (I₁ τ) := degree_gate_clamped_hit_vector_cont C (M τ) h S a 2
  have hE₀ : E₂ 0=0 := by
    funext e τ
    exact congrFun (degree_gate_clamped_log_vector_zero C τ (M τ) (hM τ) h S a hh hS hCut 2 H ha) e
  have hI₀ : I₂ 0=0 := by
    funext i τ
    exact congrFun (degree_gate_clamped_hit_vector_zero C τ (M τ) (hM τ) h S a hh hS hCut 2 H ha) i
  have hDE (s : ℝ) (hs : s∈Set.Ioo 0 S) (e : CutEdge g) (τ : CutFace T) :
      HasDerivAt (fun u=>E₂ u e τ) ((-A) (fun j=>E₂ s j τ) e+R₁ s e τ) s := by
    have heq : (-A) (fun j=>E₂ s j τ) e+R₁ s e τ=D₁ τ s e := by
      change (-A) (E₁ τ s) e+(D₁ τ s e+A (E₁ τ s) e)=D₁ τ s e
      have hneg : (-A) (E₁ τ s) e = -(A (E₁ τ s) e) :=
        congrFun (ContinuousLinearMap.neg_apply A (E₁ τ s)) e
      rw [hneg]
      abel
    rw [heq]
    exact (hasDerivAt_pi.mp (degree_gate_clamped_log_vector_time C τ (M τ) (hM τ) h S a hh hS hCut 2 H ha s hs)) e
  have hDI (s : ℝ) (hs : s∈Set.Ioo 0 S) (i) (τ : CutFace T) :
      HasDerivAt (fun u=>I₂ u i τ) (J₂ s i τ) s :=
    (hasDerivAt_pi.mp (degree_gate_clamped_hit_vector_time C τ (M τ) (hM τ) h S a hh hS hCut 2 H ha s hs)) i
  have hR₁ (τ : CutFace T) : Continuous (fun s e=>R₁ s e τ) := (hD₁ τ).add (A.continuous.comp (hE₁ τ))
  have hSrc (X W : ℝ) (hX : ∀ s∈Icc 0 S,‖degreeGateMix (E₂ s)‖≤X)
      (hW : ∀ s∈Icc 0 S,‖degreeGateMix (I₂ s)‖≤W) :
      (∀ s∈Icc 0 S,‖degreeGateMix (R₁ s)‖≤α*X+β*W+f) ∧
      (∀ s∈Icc 0 S,‖degreeGateMix (J₂ s)‖≤γ*X+δ*W+z) := by
    have hX₀ : 0≤X := (norm_nonneg _).trans (hX 0 ⟨le_rfl,hS⟩)
    have hW₀ : 0≤W := (norm_nonneg _).trans (hW 0 ⟨le_rfl,hS⟩)
    have hStep (s : ℝ) (hs : s∈Icc 0 S) :=
      degree_gate_physical_mixed_second_source g T hw (fun τ=>Z τ s) (fun τ=>Y τ s)
        a h B D G K M₁ N₁ m₁ n₁ X W m₂ n₂ ha hh hB hD hG (by dsimp [K]; positivity)
        hm₁ hn₁ hm₂ hn₂ hM₁ hN₁ hX₀ hW₀ le_rfl
        hCount (hBase s hs)
        (fun e=>⟨hMixZ s hs e,(degree_gate_mix_norm_le _ _ hX₀).mp (hX s hs) e⟩) (hOrdZ s hs)
        (fun e q hq=>⟨hMixY s hs e q hq,(degree_gate_mix_norm_le _ _ hW₀).mp (hW s hs) ⟨(e,q),hq⟩,
          fun τ=>⟨hHalf s hs τ e q hq,hOrdY s hs τ e q hq⟩⟩)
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


set_option maxHeartbeats 650000 in
theorem degree_gate_signed_physical_third_mixed (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q)
    (M : CutFace T→C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
    (hM : ∀ τ,Tendsto ((physicalCatalog g T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 (M τ)))
    (a h S P B D G m₁ n₁ m₂ n₂ m₃ n₃ M₁ N₁ M₂ N₂ : ℝ) (ha : a∈Icc (0:ℝ) 1) (hh : 0<h) (hS : 0≤S)
    (hCut : S<degreeGateNormHorizon h) (hP : 0≤P) (hB : 0≤B) (hD : 0≤D) (hG : 0≤G)
    (hm₁ : 0≤m₁) (hn₁ : 0≤n₁) (hm₂ : 0≤m₂) (hn₂ : 0≤n₂) (hm₃ : 0≤m₃) (hn₃ : 0≤n₃)
    (hM₁ : 0≤M₁) (hN₁ : 0≤N₁) (hM₂ : 0≤M₂) (hN₂ : 0≤N₂) :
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
    let f := G*(2*m₃*a*B*K+B*(3*(12*n₁*N₂+16*n₁^2*N₁)+(3*(2*m₁+6*n₁)*(2*M₂+6*N₂+12*n₁*N₁)+(2*m₁+6*n₁)^2*(2*M₁+6*N₁)+3*((2*m₂+6*n₂+12*n₁^2)+(2*m₁+6*n₁)^2)*K)))
    let z := (B/h)*(24*n₁*N₂+32*n₁^2*N₁+3*(2*m₁+4*n₁)*(2*M₂+4*N₂+8*n₁*N₁)+(2*m₁+4*n₁)^2*(2*M₁+4*N₁)+3*((2*m₂+4*n₂+8*n₁^2)+(2*m₁+4*n₁)^2)*K)
    let U := 2*P*S*(f+2*β*S*z)
    (∀ s∈Icc 0 S,‖exp ℝ ((-s) • A)‖≤P)→
    (∀ e,((C.offers e).card:ℝ)/h≤G)→
    (∀ s∈Icc 0 S,∀ τ e q,q∈C.offers e→(Y τ s e q).v a≤1/2)→
    (∀ s∈Icc 0 S,∀ τ e q,q∈C.offers e→
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ s) (Y τ s) e q).v a)|≤B ∧
      |Real.exp ((C.degreeGateParameterFaceExponent (Z τ s) (Y τ s) e q).v a)-1|≤D ∧
      |Real.exp ((C.degreeGateParameterBranchExponent (Z τ s) (Y τ s) e q).v a)|≤B)→
    (∀ s∈Icc 0 S,∀ τ e,|(Z τ s e).d a|≤m₁ ∧ |(Z τ s e).dd a|≤m₂ ∧ |(Z τ s e).ddd a|≤m₃)→
    (∀ s∈Icc 0 S,∀ τ e q,q∈C.offers e→|(Y τ s e q).d a|≤n₁ ∧ |(Y τ s e q).dd a|≤n₂ ∧ |(Y τ s e q).ddd a|≤n₃)→
    (∀ s∈Icc 0 S,∀ e,(∑ τ,|(Z τ s e).d a|)≤M₁ ∧ (∑ τ,|(Z τ s e).dd a|)≤M₂)→
    (∀ s∈Icc 0 S,∀ e q,q∈C.offers e→(∑ τ,|(Y τ s e q).d a|)≤N₁ ∧ (∑ τ,|(Y τ s e q).dd a|)≤N₂)→
    S*δ≤1/2→P*S*(α+2*β*S*γ)≤1/2→
    (∀ s∈Icc 0 S,∀ e,(∑ τ,|(Z τ s e).ddd a|)≤U) ∧
      (∀ s∈Icc 0 S,∀ e q,q∈C.offers e→(∑ τ,|(Y τ s e q).ddd a|)≤2*S*(γ*U+z)) := by
  intro C H A Z Y K α β γ δ f z U hOp hCount hHalf hBase hOrdZ hOrdY hMixZ hMixY hSmY hSmZ
  have ha₀ : 0≤a := ha.1
  let E₁ := fun τ=>C.degreeGateClampedLogVector (M τ) h S a 3
  let I₁ := fun τ=>C.degreeGateClampedHitVector (M τ) h S a 3
  let D₁ := fun τ=>C.degreeGateClampedLogRhs (M τ) τ h S a 3
  let J₁ := fun τ=>C.degreeGateClampedHitRhs (M τ) τ h S a 3
  let R₁ : ℝ→CutEdge g→CutFace T→ℝ := fun s e τ=>D₁ τ s e+A (E₁ τ s) e
  let E₂ := fun s e τ=>E₁ τ s e
  let I₂ := fun s i τ=>I₁ τ s i
  let J₂ := fun s i τ=>J₁ τ s i
  have hD₁ (τ) : Continuous (D₁ τ) := degree_gate_clamped_log_rhs_cont C τ (M τ) (hM τ) h S a hh hS hCut 3
  have hJ₁ (τ) : Continuous (J₁ τ) := degree_gate_clamped_hit_rhs_cont C τ (M τ) (hM τ) h S a hh hS hCut 3
  have hE₁ (τ) : Continuous (E₁ τ) := degree_gate_clamped_log_vector_cont C τ (M τ) (hM τ) h S a hh hS hCut 3
  have hI₁ (τ) : Continuous (I₁ τ) := degree_gate_clamped_hit_vector_cont C (M τ) h S a 3
  have hE₀ : E₂ 0=0 := by
    funext e τ
    exact congrFun (degree_gate_clamped_log_vector_zero C τ (M τ) (hM τ) h S a hh hS hCut 3 H ha) e
  have hI₀ : I₂ 0=0 := by
    funext i τ
    exact congrFun (degree_gate_clamped_hit_vector_zero C τ (M τ) (hM τ) h S a hh hS hCut 3 H ha) i
  have hDE (s : ℝ) (hs : s∈Set.Ioo 0 S) (e : CutEdge g) (τ : CutFace T) :
      HasDerivAt (fun u=>E₂ u e τ) ((-A) (fun j=>E₂ s j τ) e+R₁ s e τ) s := by
    have heq : (-A) (fun j=>E₂ s j τ) e+R₁ s e τ=D₁ τ s e := by
      change (-A) (E₁ τ s) e+(D₁ τ s e+A (E₁ τ s) e)=D₁ τ s e
      have hneg : (-A) (E₁ τ s) e = -(A (E₁ τ s) e) :=
        congrFun (ContinuousLinearMap.neg_apply A (E₁ τ s)) e
      rw [hneg]
      abel
    rw [heq]
    exact (hasDerivAt_pi.mp (degree_gate_clamped_log_vector_time C τ (M τ) (hM τ) h S a hh hS hCut 3 H ha s hs)) e
  have hDI (s : ℝ) (hs : s∈Set.Ioo 0 S) (i) (τ : CutFace T) :
      HasDerivAt (fun u=>I₂ u i τ) (J₂ s i τ) s :=
    (hasDerivAt_pi.mp (degree_gate_clamped_hit_vector_time C τ (M τ) (hM τ) h S a hh hS hCut 3 H ha s hs)) i
  have hR₁ (τ : CutFace T) : Continuous (fun s e=>R₁ s e τ) := (hD₁ τ).add (A.continuous.comp (hE₁ τ))
  have hSrc (X W : ℝ) (hX : ∀ s∈Icc 0 S,‖degreeGateMix (E₂ s)‖≤X)
      (hW : ∀ s∈Icc 0 S,‖degreeGateMix (I₂ s)‖≤W) :
      (∀ s∈Icc 0 S,‖degreeGateMix (R₁ s)‖≤α*X+β*W+f) ∧
      (∀ s∈Icc 0 S,‖degreeGateMix (J₂ s)‖≤γ*X+δ*W+z) := by
    have hX₀ : 0≤X := (norm_nonneg _).trans (hX 0 ⟨le_rfl,hS⟩)
    have hW₀ : 0≤W := (norm_nonneg _).trans (hW 0 ⟨le_rfl,hS⟩)
    have hStep (s : ℝ) (hs : s∈Icc 0 S) :=
      degree_gate_physical_mixed_third_source g T hw (fun τ=>Z τ s) (fun τ=>Y τ s)
        a h B D G K M₁ N₁ m₁ n₁ M₂ N₂ m₂ n₂ X W m₃ n₃ ha hh hB hD hG (by dsimp [K]; positivity)
        hm₁ hn₁ hm₂ hn₂ hm₃ hn₃ hM₁ hN₁ hM₂ hN₂ hX₀ hW₀ le_rfl
        hCount (hBase s hs)
        (fun e=>⟨(hMixZ s hs e).1,(hMixZ s hs e).2,(degree_gate_mix_norm_le _ _ hX₀).mp (hX s hs) e⟩) (hOrdZ s hs)
        (fun e q hq=>⟨(hMixY s hs e q hq).1,(hMixY s hs e q hq).2,(degree_gate_mix_norm_le _ _ hW₀).mp (hW s hs) ⟨(e,q),hq⟩,
          fun τ=>⟨hHalf s hs τ e q hq,hOrdY s hs τ e q hq⟩⟩)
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
