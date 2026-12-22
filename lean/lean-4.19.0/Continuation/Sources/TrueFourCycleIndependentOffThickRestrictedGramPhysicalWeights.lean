module

public import TrueFourCycleIndependentOffThickRestrictedGramGlobal
public import TrueFourCyclePrefixSignedGradientWeighted
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle JSP960.TerminalInvariants
open scoped Classical BigOperators
noncomputable section

/-- Thick-window normalization: pass the exact square cancellation
from the occupied graph to the private weights, using the h-scale
offdiagonal comparison rather than a whole-matrix norm. -/
theorem off_thick_weighted_square_offdiag
    (G : Graph) {N : ℕ} (W : Matrix (Fin N) (Fin N) ℝ)
    (p δ E : ℝ) (hp : 0≤p) (hδ : 0≤δ) (hδ₁ : δ≤1)
    (hW : ∀ u v,|W u v-signedCenter (prefixAdjacency G) p u v|≤δ*(prefixAdjacency G u v+p))
    (hRow : ∀ u : Fin N,(∑ i,prefixAdjacency G u i)≤2*(N:ℝ)*p)
    (hCode : ∀ u v : Fin N,u≠v→signedSquare (prefixAdjacency G) u v≤2*(N:ℝ)*p^2)
    (hCenter : ∀ u v : Fin N,u≠v→|signedSquare (signedCenter (prefixAdjacency G) p) u v|≤E)
    (u v : Fin N) (huv : u≠v) :
    |(W^2) u v|≤E+28*δ*(N:ℝ)*p^2 := by
  have hCol : (∑ i,prefixAdjacency G i v)≤2*(N:ℝ)*p := by
    simpa only [prefixAdjacency_symm G _ v] using hRow v
  have hPert := prefixAdjacency_perturbed_square G W hp hδ hδ₁ hW
    (hCode u v huv) (hRow u) hCol
  rw [pow_two,Matrix.mul_apply]
  change |signedSquare W u v|≤_
  have h := abs_sub_le (signedSquare W u v)
    (signedSquare (signedCenter (prefixAdjacency G) p) u v) 0
  simp only [sub_zero] at h
  apply h.trans
  linarith only [hPert,hCenter u v huv]

/-- At a physical edge the gradient's injective-label correction is
a row-square bill of size O(d), not another ambient sum. -/
theorem off_thick_signed_gradient_err_of_cubic
    {I : Type*} [Fintype I] [DecidableEq I] (W : Matrix I I ℝ)
    (B D : ℝ) (hB : 0≤B)
    (h0 : ∀ u,W u u=0) (hEntry : ∀ u v,|W u v|≤B)
    (hDiag : ∀ u,|(W^2) u u|≤D) (u v : I) :
    |signedGradient W u v|≤|(W^3) u v|+B*(2*D+B^2) := by
  have h2 (a b : I) : signedSquare W a b=(W^2) a b := by rw [pow_two,Matrix.mul_apply]; rfl
  have h3 : (∑ a, W u a * signedSquare W a v)=(W^3) u v := by
    calc
      _ = (W * W^2) u v := by simp only [h2, Matrix.mul_apply]
      _ = _ := congrArg (fun M : Matrix I I ℝ => M u v) (pow_succ' W 2).symm
  have hB2 : |W v u * W u v|≤B^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul (hEntry v u) (hEntry u v) (abs_nonneg _) hB
  have hInside : |(W^2) u u+(W^2) v v-W v u*W u v|≤2*D+B^2 := by
    have h := abs_add_le ((W^2) u u+(W^2) v v) (-(W v u*W u v))
    rw [←sub_eq_add_neg,abs_neg] at h
    exact h.trans
      ((add_le_add ((abs_add_le _ _).trans (add_le_add (hDiag u) (hDiag v))) hB2).trans_eq
        (by ring))
  rw [signedGradient_formula W u v h0,h3,h2,h2]
  have h := abs_add_le ((W^3) u v) (-(W u v * ((W^2) u u+(W^2) v v-W v u*W u v)))
  rw [←sub_eq_add_neg,abs_neg] at h
  refine h.trans (add_le_add_right ?_ _)
  rw [abs_mul]
  exact mul_le_mul (hEntry u v) hInside (abs_nonneg _) hB

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
