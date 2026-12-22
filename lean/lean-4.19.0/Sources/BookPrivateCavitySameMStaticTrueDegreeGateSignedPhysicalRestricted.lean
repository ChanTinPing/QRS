module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalGramProfiles
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section

theorem degree_gate_physical_kernel_restricted_profile (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (h s B m n ζ w : ℝ) (hh : 0<h) (hs : 0≤s)
    (hB : 0≤B) (hm : 0≤m) (hn : 0≤n) (hζ : 0≤ζ) :
    let C := degreeGatePhysicalC g T hw h
    let A := degreeGateConjugate degreeGateToEuclidean C
    let b := fun i : CutEdge g=>EuclideanSpace.single i (1:ℝ)
    let X := fun τ i=>degreeGateSignedFirstKernel C h s (fun x=>degreeGateIncWeight τ.1 x.1) i
    let E₁ := s*(m*(B*s^2*n)+((2/h)*(s+1))*(B*s*m))
    let E₂ := s*(B*s*m*n+((2/h)*(s+1))*B*m)
    (∀ t∈Icc 0 s,‖exp ((-t) • C)‖≤B)→
    (∀ i,‖A (b i)‖≤m ∧ ‖A (A (b i))‖≤n)→
    (∀ i : CutEdge g, |degreeGateIncDegree T i.1/h-1|≤ζ)→
    ∀ i j : CutEdge g,
      (i=j ∨ (i≠j ∧ ∃ q : CutFace T,i.1∈q.1.edges ∧ j.1∈q.1.edges))→
      |h*⟪A (b i),A (b j)⟫-(if i=j then 2 else 0)|≤w→
      |(∑ τ : CutFace T,X τ i*degreeGateIncWeight τ.1 j.1)-(if i=j then 0 else s)|≤
      h*E₁+h*E₂+(h*ζ)*(E₁+s/h+(s^2/2)*((2+w)/h)+(2/h)*|s^2/2-s|)+|s-s^2/2| *w := by
  intro C A b X E₁ E₂ hOp hNorm hRow i j hRel hCov
  let K := degreeGateSignedKernelOperator A h s
  let G := degreeGateSignedGram univ (degreeGatePhysicalWeight g T)
  let z := degreeGateIncDegree T j.1-h
  have hGy : G (b j)=h • b j+h • A (b j)+z • b j :=
    degree_gate_physical_gram_basis g T hw h hh j
  have hR := (degree_gate_physical_kernel_readouts g T hw h s i j).2
  change (∑ τ : CutFace T,X τ i*degreeGateIncWeight τ.1 j.1)=⟪b i,K (G (b j))⟫ at hR
  rw [hR]
  have hEst := degree_gate_physical_kernel_intermediate_estimates g T hw h s B m n hh hs hB hm hn hOp hNorm
  have hz : |z|≤h*ζ := by
    have h : z=h*(degreeGateIncDegree T j.1/h-1) := by dsimp [z]; field_simp
    rw [h, abs_mul,abs_of_nonneg hh.le]
    exact mul_le_mul_of_nonneg_left (hRow j) hh.le
  have hPeer := degree_gate_physical_basis_eval g T hw h i j
  change ⟪b i,b j⟫=(if i=j then 1 else 0) ∧
    ⟪b i,A (b j)⟫=degreeGateNormalizedAdj T h i.1 j.1 at hPeer
  have h0 : |⟪b i,b j⟫|≤1 := by simp only [hPeer.1]; split_ifs <;> norm_num
  have h1 : |⟪b i,A (b j)⟫|≤1/h := by
    rw [hPeer.2,degreeGateNormalizedAdj,degree_gate_adj_is_indicator,abs_div,abs_of_nonneg hh.le]
    apply div_le_div_of_nonneg_right _ hh.le
    split_ifs <;> norm_num
  have h2 : |⟪A (b i),A (b j)⟫|≤(2+w)/h := by
    apply (le_div_iff₀ hh).mpr
    rw [show |⟪A (b i),A (b j)⟫| *h=|h*⟪A (b i),A (b j)⟫| by
      rw [abs_mul,abs_of_nonneg hh.le,mul_comm]]
    have hF : |(if i=j then (2:ℝ) else 0)|≤2 := by split_ifs <;> norm_num
    have hA := (abs_add_le (h*⟪A (b i),A (b j)⟫-(if i=j then 2 else 0))
      (if i=j then 2 else 0)).trans (add_le_add hCov hF)
    rw [sub_add_cancel] at hA
    exact hA.trans_eq (add_comm _ _)
  have hK : |⟪b i,K (b j)⟫|≤E₁+s/h+(s^2/2)*((2+w)/h)+(2/h)*|s^2/2-s| := by
    let R := s*⟪b i,A (b j)⟫-s^2/2*⟪A (b i),A (b j)⟫+
      (2/h)*(s^2/2-s)*⟪b i,b j⟫
    have hp₁ : |s*⟪b i,A (b j)⟫|≤s/h := by
      rw [abs_mul,abs_of_nonneg hs,show s/h=s*(1/h) by ring]
      exact mul_le_mul_of_nonneg_left h1 hs
    have hp₂ : |s^2/2*⟪A (b i),A (b j)⟫|≤(s^2/2)*((2+w)/h) := by
      rw [abs_mul,abs_of_nonneg (show 0≤s^2/2 by positivity)]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    have hp₃ : |(2/h)*(s^2/2-s)*⟪b i,b j⟫|≤(2/h)*|s^2/2-s| := by
      rw [abs_mul,abs_mul,abs_of_nonneg (show 0≤2/h by positivity)]
      exact (mul_le_mul_of_nonneg_left h0 (show 0≤(2/h)*|s^2/2-s| by positivity)).trans_eq (mul_one _)
    have hp : |R|≤s/h+(s^2/2)*((2+w)/h)+(2/h)*|s^2/2-s| :=
      (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hp₁ hp₂)) hp₃)
    have H := (abs_add_le (⟪b i,K (b j)⟫-R) R).trans (add_le_add (hEst.2 i j).1 hp)
    rw [sub_add_cancel] at H
    exact H.trans_eq (by ring)
  have hBudget : h*E₁+h*E₂+|z| *|⟪b i,K (b j)⟫|+|s-s^2/2| *w≤
      h*E₁+h*E₂+(h*ζ)*(E₁+s/h+(s^2/2)*((2+w)/h)+(2/h)*|s^2/2-s|)+|s-s^2/2| *w := by
    apply add_le_add_left
    apply add_le_add_right
    exact mul_le_mul hz hK (abs_nonneg _) (mul_nonneg hh.le hζ)
  rcases hRel with hij|⟨hij,q,hi,hj⟩
  · subst j
    simp only [ite_true,sub_zero] at hCov ⊢
    have hxx := (degree_gate_physical_basis_eval g T hw h i i).1
    have hx : ⟪b i,b i⟫=1 := by simpa only [ite_eq_left rfl] using! hxx
    exact (degree_gate_signed_restricted_center_diagonal A K G h s z E₁ E₂ w (b i) hh hGy hx
      (degree_gate_physical_basis_same g T hw h i) hCov (hEst.2 i i).1 (hEst.2 i i).2).trans hBudget
  · simp only [ite_eq_right hij,sub_zero] at hCov ⊢
    have hxy := (degree_gate_physical_basis_eval g T hw h i j).1
    have hx : ⟪b i,b j⟫=0 := by simpa only [ite_eq_right hij] using hxy
    exact (degree_gate_signed_restricted_center_neighbor A K G h s z E₁ E₂ w (b i) (b j) hh hGy hx
      (degree_gate_physical_basis_incident g T hw h hh i j hij q hi hj) hCov
      (hEst.2 i j).1 (hEst.2 i j).2).trans hBudget

end
end JSP960.BookPrivateCavity
