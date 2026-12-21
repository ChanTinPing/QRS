module

-- Source-only: unrestricted signed open sector from a real common-field arm certificate.
public import TrueFourCycleAdjacentOpenEndpointRestore
public import TrueFourCycleEffectiveSignedPrefixHeadBudget
public import TrueFourCycleEffectiveSignedPrefixSpokeCentre
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix Set
open JSP960.BookJointSurvival JSP960.BookPrivateCavity JSP960.RemovalProcess JSP960.TerminalInvariants
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped BigOperators Topology Classical
noncomputable section

theorem adjacent_open_free_mass_of_signed_flow {I : Type*} [Fintype I] [DecidableEq I]
    (F : ℝ→EffectiveEucEnd I) {U P A : ℝ}
    (hF : Continuous F) (hA : 0≤A) (hNorm : ∀ t,‖F t‖≤A)
    (hFlow : ∀ s∈Icc 0 U,effectiveTwoMarginals (effectiveOrderedEvolution false s F U) P)
    (hU : 0≤U) (hP : 0≤P)
    (Z : ℝ×ℝ→Matrix I I ℝ) (R : ℝ→Matrix I I ℝ) (hZ : Continuous Z) (hR : Continuous R)
    (hZRow : ∀ z∈Icc 0 U ×ˢ Icc 0 U,∀ i,rowAbs (Z z) i≤32*Real.exp (min z.1 z.2))
    (hRRow : ∀ s∈Icc 0 U,∀ i,rowAbs (R s) i≤4)
    (u v : I→ℝ) (hu : ∀ i,|u i|≤2*Real.exp (-U)) (hv : ∀ j,|v j|≤2*Real.exp (-U)) :
    let E (s : ℝ) := effectiveArmTotal F false s U
    let spoke := effectiveEntryIntegral ((volume : Measure (ℝ×ℝ)).restrict (Icc 0 U ×ˢ Icc 0 U))
      (fun z=>E z.1*Z z*(E z.2)ᵀ)
    let face := effectiveEntryIntegral ((volume : Measure ℝ).restrict (Icc 0 U))
      (fun s=>E s*(Real.exp s • R s)*(E s)ᵀ)
    effectiveEntryAbsSum (adjacentOpenEndpointWeighted u v (spoke+face))≤
      528*P^2*(Fintype.card I:ℝ)*Real.exp (-U) := by
  intro E spoke face
  have hE : Continuous E :=
    (effective_arm_total_joint_continuous F hF false hA hNorm).comp (continuous_id.prodMk continuous_const)
  have hCol (s : ℝ) (hs : s∈Icc 0 U) (i : I) : columnAbs (E s) i≤P :=
    (hFlow s hs).2 i
  let N := (Fintype.card I:ℝ)
  have hZSum (z : ℝ×ℝ) (hz : z∈Icc 0 U ×ˢ Icc 0 U) :
      effectiveEntryAbsSum (Z z)≤(32*N)*Real.exp (min z.1 z.2) := by
    unfold effectiveEntryAbsSum
    calc
      _≤∑ _ : I,32*Real.exp (min z.1 z.2) := Finset.sum_le_sum (fun i _=>hZRow z hz i)
      _=_ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N]; ring
  have hSpoke : effectiveEntryAbsSum spoke ≤ (P*P)*(32*N)*(4*Real.exp U) :=
    adjacent_open_spoke_equal_phase_entry_sum E E Z hU hP hP (by unfold N; positivity)
      hE hE hZ hCol hCol hZSum
  have hFaceSum (s : ℝ) (hs : s∈Icc 0 U) :
      effectiveEntryAbsSum (Real.exp s • R s)≤(4*N)*Real.exp s := by
    unfold effectiveEntryAbsSum
    calc
      _≤∑ _ : I,4*Real.exp s := by
        apply Finset.sum_le_sum
        intro i _
        unfold rowAbs
        simp only [Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (Real.exp_nonneg s),←Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left (hRRow s hs i) (Real.exp_nonneg s)).trans_eq (mul_comm _ _)
      _=_ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,N]; ring
  have hFace : effectiveEntryAbsSum face ≤ (P*P)*(4*N)*Real.exp U :=
    adjacent_open_face_equal_phase_entry_sum E E (fun s=>Real.exp s • R s) hU hP hP
      (by unfold N; positivity) hE hE (Real.continuous_exp.smul hR) hCol hCol hFaceSum
  exact (adjacent_open_endpoint_restored_decay u v spoke face (by norm_num) (by norm_num)
    hu hv hSpoke hFace).trans_eq (by unfold N; ring)

#print axioms adjacent_open_free_mass_of_signed_flow
end
end JSP960.TrueFourCycle
