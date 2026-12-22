module

public import TrueFourCycleIndependentOffThickRestrictedGramGenerator
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

/-- Injective labels are restored explicitly before multiplying by the
per-resource raw drift; the term under the square root is the genuine
occupied-direction cardinal times the compressed signed square mass. -/
theorem off_thick_restricted_gradient_sum
    {I : Type*} [Fintype I] [DecidableEq I]
    (W : Matrix I I ℝ) (r : ℝ) (hr : 0≤r)
    (hSym : W.transpose=W) (h0 : ∀ u,W u u=0)
    (R : I→Finset I) (B D E d : ℝ)
    (hB : 0≤B) (hD : 0≤D) (hE : 0≤E) (hd : 0≤d)
    (hR : ∀ u,((R u).card:ℝ)≤d)
    (hWE : ∀ i j,|W i j|≤B)
    (hDiag : ∀ i,|(W^2) i i|≤D) (hOff : ∀ i j,i≠j→|(W^2) i j|≤E) :
    let M := ∑ u,((R u).card:ℝ)
    (∑ u,∑ i∈R u,|signedGradient (fun a b=>r*W a b) i u|) ≤
      r^3*(Real.sqrt (M*(D+d*E)*(∑ u,∑ i,((W^2) i u)^2))+M*(B*(2*D+B^2))) := by
  intro M
  let P := ∑ u,∑ i∈R u,|(W^3) i u|
  let T := M*(D+d*E)*(∑ u,∑ i,((W^2) i u)^2)
  have hRow (u i : I) (_ : i∈R u) : (∑ j∈R u,|(W^2) i j|)≤D+d*E :=
    off_thick_restricted_square_row_cap (W^2) (R u) d D E (hR u) hD hE hDiag hOff i
  have hSq := off_thick_restricted_cubic_global W hSym R (D+d*E) (by positivity) hRow
  have hS : P≤Real.sqrt T := by
    have hT : 0≤T := by unfold T M; positivity
    exact (Real.le_sqrt (by unfold P; positivity) hT).mpr hSq
  have hOne (u i : I) :
      |signedGradient (fun a b=>r*W a b) i u|≤r^3*(|(W^3) i u|+B*(2*D+B^2)) := by
    rw [signedGradient_scale (fun a b => W a b) i u r, abs_mul,
      abs_of_nonneg (pow_nonneg hr 3)]
    exact mul_le_mul_of_nonneg_left
      (off_thick_signed_gradient_err_of_cubic W B D hB h0 hWE hDiag i u) (by positivity)
  refine (Finset.sum_le_sum (fun u _=>Finset.sum_le_sum (fun i _=>hOne u i))).trans ?_
  simp_rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  have hSum : (∑ u,((R u).card:ℝ)*(B*(2*D+B^2)))=M*(B*(2*D+B^2)) := by rw [Finset.sum_mul]
  rw [hSum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add_left hS _

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
