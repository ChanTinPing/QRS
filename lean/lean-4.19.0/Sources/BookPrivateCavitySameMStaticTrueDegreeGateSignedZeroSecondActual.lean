module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedZeroSecondResource
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedZeroSecondAlgebra
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterTimeVectorFlow
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset Filter NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 650000 in
theorem degree_gate_signed_zero_physical_second_profile (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q)
    (L : CutFace T→C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
    (hL : ∀ τ,Tendsto ((physicalCatalog g T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 (L τ)))
    (h S P B W D : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h)
    (hP : 0≤P) (hB : 0≤B) (hW : 0≤W) (hD : 0≤D) :
    let C := physicalCatalog g T hw
    let H := degree_gate_physical_catalog_incident g T hw
    let A := (C.degreeGateIncidence H).transition h
    let Z := fun τ=>C.degreeGateParameterClampedLog (L τ) h S
    let Y := fun τ=>degreeGateParameterClampedHit (L τ) h S
    let k : CutEdge g→CutFace T→CutFace T→ℝ := fun e q τ=>if degreeGateAttenuated e.1 q.1 τ.1 then 1 else 0
    (∀ s∈Icc 0 S,‖exp ℝ ((-s) • A)‖≤P)→
    (∀ e,((C.offers e).card:ℝ)/h≤B ∧ |((C.offers e).card:ℝ)/h-1|≤W)→
    (∀ s∈Icc 0 S,∀ e q,q∈C.offers e→
      |(∑ τ,C.degreeGateZeroSecondCandidate (Z τ s) (Y τ s) e q (k e q τ))+4*s+4*s^2|≤D)→
    ∀ e,|(∑ τ,(Z τ S e).dd 0)+2*S^2|≤P*S*(B*D+(4*S+4*S^2)*W+4*S^2*W) := by
  intro C H A Z Y k hExp hRow hBound e
  let V := fun τ=>C.degreeGateClampedLogVector (L τ) h S 0 2
  let F := fun τ=>C.degreeGateClampedLogRhs (L τ) τ h S 0 2
  let U : ℝ→CutEdge g→ℝ := fun t=>∑ τ,V τ t
  let J : ℝ→CutEdge g→ℝ := fun t=>∑ τ,F τ t
  let w : CutEdge g→ℝ := fun _=>1
  let E : ℝ→CutEdge g→ℝ := fun t=>J t+A (U t)+(4*t+4*t^2) • w
  let ε := B*D+(4*S+4*S^2)*W
  have hA : (0:ℝ)∈Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hU : Continuous U := continuous_finset_sum _ (fun τ _=>degree_gate_clamped_log_vector_cont C τ (L τ) (hL τ) h S 0 hh hS hCut 2)
  have hJ : Continuous J := continuous_finset_sum _ (fun τ _=>degree_gate_clamped_log_rhs_cont C τ (L τ) (hL τ) h S 0 hh hS hCut 2)
  have hE : Continuous E := (hJ.add (A.continuous.comp hU)).add (by fun_prop)
  have hU0 : U 0=0 := by
    unfold U
    have hZero (τ : CutFace T) : V τ 0=0 := degree_gate_clamped_log_vector_zero C τ (L τ) (hL τ) h S 0 hh hS hCut 2 H hA
    simp [hZero]
  have hDU (t : ℝ) (ht : t∈Ioo 0 S) :
      HasDerivAt U ((-A) (U t)+(-4*t-4*t^2) • w+E t) t := by
    have h := HasDerivAt.sum (u:=univ) (fun τ (_ : τ∈(univ:Finset (CutFace T)))=>
      degree_gate_clamped_log_vector_time C τ (L τ) (hL τ) h S 0 hh hS hCut 2 H hA t ht)
    have hAlgebra : (-A) (U t)+(-4*t-4*t^2) • w+E t=J t := by
      unfold E
      simp only [ContinuousLinearMap.neg_apply]
      module
    rw [hAlgebra]
    exact h
  have hAw : ‖A w-(2:ℝ) • w‖≤2*W := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hEval : A w i=2*((C.offers i).card:ℝ)/h := by
      unfold A
      rw [PrivateIncidence.transition_apply,degree_gate_incidence_sum]
      simp only [w,one_add_one_eq_two,sum_const,nsmul_eq_mul,card_attach]
      ring
    rw [Real.norm_eq_abs]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, w, mul_one] at *
    change |A w i-2|≤2*W
    rw [hEval,show 2*((C.offers i).card:ℝ)/h-2=2*(((C.offers i).card:ℝ)/h-1) by ring,
      abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    exact mul_le_mul_of_nonneg_left (hRow i).2 (by norm_num)
  have hNorm (t : ℝ) (ht : t∈Icc 0 S) : ‖E t‖≤ε := by
    apply (pi_norm_le_iff_of_nonneg (by dsimp [ε]; positivity)).mpr
    intro i
    have hh := degree_gate_physical_zero_second_sum_source g T hw (fun τ=>Z τ t) (fun τ=>Y τ t)
      h t B W D hh ht.1 hD i (hRow i).1 (hRow i).2 (hBound t ht i)
    have hu : U t=(fun i=>∑ τ,(Z τ t i).dd 0) := by
      funext i
      unfold U
      rw [Finset.sum_apply]
      rfl
    have hj : J t i=∑ τ,(C.degreeGateParameterLogForce τ (Z τ t) (Y τ t) h i).dd 0 := by
      unfold J
      rw [Finset.sum_apply]
      rfl
    rw [Real.norm_eq_abs]
    simp only [E, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w, mul_one]
    rw [hu,hj]
    have hScaled : 4*t+4*t^2≤4*S+4*S^2 := add_le_add
      (mul_le_mul_of_nonneg_left ht.2 (by norm_num))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) (by norm_num))
    simpa only [add_assoc] using hh.trans (add_le_add_left (mul_le_mul_of_nonneg_right hScaled hW) _)
  have HH := degree_gate_signed_second_parabolic_profile A w U E S P (2*W) ε hS hP (by positivity)
    (by dsimp [ε]; positivity) hU.continuousOn hE.continuousOn hU0 hAw hDU hExp hNorm
  have h := (norm_le_pi_norm (U S+(2*S^2) • w) e).trans HH
  have hQ : U S e=∑ τ,(Z τ S e).dd 0 := by
    unfold U
    rw [Finset.sum_apply]
    rfl
  rw [show (U S+(2*S^2) • w) e=U S e+2*S^2 from by simp [w],Real.norm_eq_abs,hQ] at h
  exact h.trans_eq (by dsimp [ε]; ring)

end
end JSP960.BookPrivateCavity
