module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalKChildren
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedRestrictedAggregate
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_physical_signed_kernel_substitution (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (f X : CutFace T→CutEdge g→ℝ) (ε M₁ M₂ R : ℝ)
    (hε : 0≤ε) (hClose : ∀ τ i,|f τ i-X τ i|≤ε) (hF : ∀ i,∑ τ,|f τ i|≤M₁)
    (hX : ∀ i,∑ τ,|X τ i|≤M₂) (hR : ∀ i,(((physicalCatalog g T hw).offers i).card:ℝ)≤R) :
    (∀ i j : CutEdge g, |(∑ τ,f τ i*f τ j)-(∑ τ,X τ i*X τ j)|≤ε*(M₁+M₂)) ∧
      ∀ i j : CutEdge g, |(∑ τ,f τ i*degreeGateIncWeight τ.1 j.1)-
          (∑ τ,X τ i*degreeGateIncWeight τ.1 j.1)|≤ε*R := by
  refine ⟨?_,?_⟩
  · intro i j
    exact degree_gate_signed_product_substitution univ (fun τ=>f τ i) (fun τ=>X τ i)
      (fun τ=>f τ j) (fun τ=>X τ j) ε M₁ M₂ hε (fun τ _=>hClose τ i) (fun τ _=>hClose τ j) (hF j) (hX i)
  · intro i j
    rw [←sum_sub_distrib]
    simp_rw [←sub_mul]
    have H := degree_gate_signed_product_mixed_bound univ (fun τ=>f τ i-X τ i)
      (fun τ=>degreeGateIncWeight τ.1 j.1) ε (fun τ _=>hClose τ i)
    rw [degree_gate_physical_signed_weight_count g T hw j] at H
    exact H.trans (mul_le_mul_of_nonneg_left (hR j) hε)

theorem degree_gate_physical_first_log_signed_children (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (e : CutEdge g) (q : CutFace T)
    (hq : q∈(physicalCatalog g T hw).offers e) (f : CutFace T→CutEdge g→ℝ) (s E M : ℝ) :
    let C := physicalCatalog g T hw
    let x := fun τ=>f τ (C.left e q)
    let y := fun τ=>f τ (C.right e q)
    let w₁ := fun τ : CutFace T=>degreeGateIncWeight τ.1 (C.left e q).1
    let w₂ := fun τ : CutFace T=>degreeGateIncWeight τ.1 (C.right e q).1
    let k := fun τ : CutFace T=>if degreeGateAttenuated e.1 q.1 τ.1 then (1:ℝ) else 0
    |∑ τ,w₁ τ*x τ|≤E→|∑ τ,w₂ τ*y τ|≤E→
    |(∑ τ,w₁ τ*y τ)-s|≤E→|(∑ τ,w₂ τ*x τ)-s|≤E→|x q|≤M→|y q|≤M→
    |(∑ τ,k τ*(x τ+y τ))-2*s|≤4*E+4*M := by
  intro C x y w₁ w₂ k h1 h2 h3 h4 h5 h6
  exact degree_gate_signed_restricted_child_logs univ k w₁ w₂ x y q (mem_univ _) s E M
    (fun τ _=>degree_gate_physical_k_children g T hw e q hq τ) h1 h2 h3 h4 h5 h6

end
end JSP960.BookPrivateCavity
