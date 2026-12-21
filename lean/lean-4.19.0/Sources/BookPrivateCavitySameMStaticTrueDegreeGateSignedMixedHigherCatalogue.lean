module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedHigherResidual
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedMixedProfiles
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators
noncomputable section
variable {E T : Type} [Fintype T]

/-- Higher-order perturbation criterion: actual raw face-profile residuals
sum before division by the common normalizing triangle rate. -/
theorem degree_gate_signed_mixed_catalog_higher_resource (C : Catalog (E:=E) (T:=T))
    (top : T→E→ℝ) (force : T→ℝ) (raw : T→T→ℝ)
    (h L : ℝ) (hh : 0<h) (e : E)
    (hf : ∀ τ,force τ=-(∑ q∈C.offers e,raw q τ)/h)
    (hr : ∀ q∈C.offers e,∑ τ,|raw q τ-(top τ (C.left e q)+top τ (C.right e q))|≤L) :
    (∑ τ,|force τ+
      ((∑ q∈C.offers e,(top τ (C.left e q)+top τ (C.right e q)))/h)|)≤
      ((C.offers e).card:ℝ)/h*L := by
  let R := fun q τ=>raw q τ-(top τ (C.left e q)+top τ (C.right e q))
  have H := degree_gate_mixed_resource_sum_exchange (C.offers e) (univ:Finset T) R h L hh hr
  have heq (τ : T) : |force τ+((∑ q∈C.offers e,(top τ (C.left e q)+top τ (C.right e q)))/h)| =
      |(∑ q∈C.offers e,R q τ)/h| := by
    rw [hf]
    simp only [R,Finset.sum_sub_distrib]
    let f := ∑ q∈C.offers e,raw q τ
    let l := ∑ q∈C.offers e,(top τ (C.left e q)+top τ (C.right e q))
    change |(-f)/h+l/h|=|(f-l)/h|
    rw [show (-f)/h+l/h=-((f-l)/h) by ring,abs_neg]
  simp_rw [heq]
  exact H.trans_eq (by ring)

end
end JSP960.BookPrivateCavity
