module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalMatrix
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedKernelGram
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section

def degreeGatePhysicalWeight (g : Graph) (T : Finset Offer) (τ : CutFace T) : EuclideanSpace ℝ (CutEdge g) :=
  degreeGateToEuclidean (fun e=>degreeGateIncWeight τ.1 e.1)

theorem degree_gate_physical_weight_comp (g : Graph) (T : Finset Offer) (τ : CutFace T) (i : CutEdge g) :
    degreeGatePhysicalWeight g T τ i=degreeGateIncWeight τ.1 i.1 := rfl

theorem degree_gate_physical_gram_comp (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (h : ℝ) (hh : 0<h) (u : EuclideanSpace ℝ (CutEdge g)) (i : CutEdge g) :
    let G := degreeGateSignedGram Finset.univ (degreeGatePhysicalWeight g T)
    let A := degreeGateConjugate degreeGateToEuclidean (degreeGatePhysicalC g T hw h)
    (G u) i=degreeGateIncDegree T i.1*u i+h*(A u) i := by
  intro G A
  let w := degreeGatePhysicalWeight g T
  let L : EuclideanSpace ℝ (CutEdge g)→L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (degreeGateToEuclidean.symm.toContinuousLinearMap)
  have hwE (τ : CutFace T) (j : CutEdge g) : w τ j=degreeGateIncWeight τ.1 j.1 := rfl
  have hGram (j : CutEdge g) : (∑ τ : CutFace T, w τ i*w τ j) =
      (if i.1=j.1 then degreeGateIncDegree T i.1 else 0)+degreeGateTriangleAdj T i.1 j.1 := by
    simp_rw [hwE]
    rw [Finset.univ_eq_attach T,Finset.sum_attach T (fun τ=>degreeGateIncWeight τ i.1*degreeGateIncWeight τ j.1)]
    exact degree_gate_incidence_gram T i.1 j.1
  have hInner (τ : CutFace T) : ⟪w τ,u⟫=∑ j,w τ j*u j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct,star_trivial,mul_comm]
  have hStep : (G u) i=(∑ j,(∑ τ : CutFace T,w τ i*w τ j)*u j) := by
    change L (G u)=_
    change L (degreeGateSignedGram univ w u)=_
    rw [degree_gate_signed_gram_apply,map_sum]
    simp_rw [map_smul,smul_eq_mul,hInner]
    change (∑ τ : CutFace T,(∑ j,w τ j*u j)*w τ i)=_
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    exact sum_congr rfl (fun τ _=>by ring)
  rw [hStep]
  simp_rw [hGram,add_mul,sum_add_distrib]
  have hD : (∑ j : CutEdge g,(if i.1=j.1 then degreeGateIncDegree T i.1 else 0)*u j)=degreeGateIncDegree T i.1*u i := by
    have heq (j : CutEdge g) : (i.1=j.1)=(j=i) := propext
      ⟨fun h=>Subtype.ext h.symm,fun h=>congrArg Subtype.val h.symm⟩
    simp only [heq,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [hD]
  congr 1
  change _=h*((degreeGateConjugate degreeGateToEuclidean (degreeGatePhysicalC g T hw h)) u) i
  rw [degree_gate_euclidean_apply]
  simp_rw [degree_gate_physicalC_entry,degreeGateNormalizedAdj,mul_sum]
  apply sum_congr rfl
  intro j _
  field_simp

theorem degree_gate_physical_gram_noise_norm (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (h ζ : ℝ) (hh : 0<h) (hζ : 0≤ζ)
    (hRow : ∀ i : CutEdge g, |degreeGateIncDegree T i.1/h-1|≤ζ) :
    let G := degreeGateSignedGram Finset.univ (degreeGatePhysicalWeight g T)
    let A := degreeGateConjugate degreeGateToEuclidean (degreeGatePhysicalC g T hw h)
    ‖G-h • (1:EuclideanSpace ℝ (CutEdge g)→L[ℝ] EuclideanSpace ℝ (CutEdge g))-h • A‖ ≤ h*ζ := by
  intro G A
  let E := G-h • (1:EuclideanSpace ℝ (CutEdge g)→L[ℝ] EuclideanSpace ℝ (CutEdge g))-h • A
  change ‖E‖≤h*ζ
  apply E.opNorm_le_bound (by positivity)
  intro u
  have hComp (i : CutEdge g) : (E u) i=(degreeGateIncDegree T i.1-h)*u i := by
    have hGcomp := degree_gate_physical_gram_comp g T hw h hh u i
    change (G u) i=degreeGateIncDegree T i.1*u i+h*(A u) i at hGcomp
    change (G u) i-h*u i-h*(A u) i=_
    rw [hGcomp]
    ring
  have hB (i : CutEdge g) : |degreeGateIncDegree T i.1-h|≤h*ζ := by
    have hEq : degreeGateIncDegree T i.1-h=h*(degreeGateIncDegree T i.1/h-1) := by
      field_simp
    rw [hEq,abs_mul,abs_of_nonneg hh.le]
    exact mul_le_mul_of_nonneg_left (hRow i) hh.le
  have hSq : ‖E u‖^2≤(h*ζ*‖u‖)^2 := by
    rw [degree_gate_euclidean_norm_sq,mul_pow,degree_gate_euclidean_norm_sq,mul_sum]
    apply sum_le_sum
    intro i _
    rw [hComp,mul_pow]
    exact mul_le_mul_of_nonneg_right
      (by rw [←sq_abs (degreeGateIncDegree T i.1-h)]; exact pow_le_pow_left₀ (abs_nonneg _) (hB i) 2) (sq_nonneg _)
  nlinarith only [hSq,norm_nonneg (E u),mul_nonneg (mul_nonneg hh.le hζ) (norm_nonneg u)]

end
end JSP960.BookPrivateCavity
