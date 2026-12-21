module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedKernelBound
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPhysicalGramNorm
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset Set NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_physical_first_kernel_rows (g : Graph) (T : Finset Offer) (hw : ∀ t∈T,Eligible g t)
    (h s P : ℝ) (hh : 1≤h) (hs : 0≤s) (hP : 1≤P) (hsP : s≤P) :
    let C := degreeGatePhysicalC g T hw h
    (∀ t∈Set.Icc 0 s,‖exp ℝ ((-t) • C)‖≤P) →
    (∀ e : CutEdge g, degreeGateIncDegree T e.1≤2*h) →
    (∀ e : CutEdge g, ((physicalCatalog g T hw).offers e).card≤(2*h:ℝ)) →
    ∀ e : CutEdge g,∑ τ : CutFace T,
      |degreeGateSignedFirstKernel C h s (fun j=>degreeGateIncWeight τ.1 j.1) e|≤16*P^3*h := by
  intro C hOp hDegree hRows e
  have hh0 : 0<h := zero_lt_one.trans_le hh
  have hP0 : 0≤P := zero_le_one.trans hP
  let W := fun (e : CutEdge g) (τ : CutFace T)=>degreeGateIncWeight τ.1 e.1
  have hRow (e : CutEdge g) : (∑ τ,|W e τ|)≤2*h := by
    have hEq : (∑ τ,|W e τ|)=degreeGateIncDegree T e.1 := by
      unfold W
      rw [univ_eq_attach,sum_attach T (fun τ=>|degreeGateIncWeight τ e.1|)]
      unfold degreeGateIncWeight degreeGateIncDegree
      simp_rw [apply_ite,abs_one,abs_zero]
      simp [←sum_filter]
    rw [hEq]
    exact hDegree e
  have hC : ‖C‖≤4 := (degree_gate_physicalC_roster_norms g T hw h hh0 hRows).1
  have hK := degree_gate_first_kernel_uniform_mixed C W (2*h) P h s
    (by positivity) hP0 hh0 hs hRow hOp e
  refine hK.trans ?_
  have hInv : 2/h≤2 := (div_le_iff₀ hh0).mpr (by linarith)
  have hNorm : ‖C‖+(2/h)*(s+1)≤8*P := by
    have h := mul_le_mul hInv (show s+1≤P+1 by linarith) (by positivity) (by norm_num : (0:ℝ)≤2)
    linarith only [hC,h,hP]
  calc
    _≤(P*P)*(8*P)*(2*h) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ hNorm ?_ (by positivity)) (by positivity)
      · exact mul_le_mul_of_nonneg_right hsP hP0
      · positivity
    _=_ := by ring

end
end JSP960.BookPrivateCavity
