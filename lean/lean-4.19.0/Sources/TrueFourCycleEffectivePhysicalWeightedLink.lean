module

public import TrueFourCycleEffectivePhysicalStarCompression
public import TrueFourCycleEffectiveHeterogeneousSchur
public import Mathlib.Analysis.CStarAlgebra.Matrix
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.RemovalProcess JSP960.TerminalInvariants
open Matrix
open scoped BigOperators
noncomputable section
noncomputable local instance : DecidableEq Offer := Classical.decEq _

def effectiveMatrixCLM {I : Type*} [Fintype I] [DecidableEq I] :
    Matrix I I ℝ ≃⋆ₐ[ℝ] (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) :=
  (Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ))

def effectiveWeightedLink {I : Type*} (B : Matrix I I ℝ)
    (x y : I→I→ℝ) : Matrix I I ℝ := fun i j=>B i j*x i j*y i j

theorem effective_euclidean_matrix_entry {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (i j : I) :
    (effectiveMatrixCLM M) (EuclideanSpace.single j 1) i=M i j := by
  change (M *ᵥ WithLp.equiv 2 (I→ℝ) (EuclideanSpace.single j 1)) i = _
  suffices h : WithLp.equiv 2 (I→ℝ) (EuclideanSpace.single j 1)=Pi.single j (1:ℝ) by
    rw [h,Matrix.mulVec_single_one]; rfl
  ext k
  simp [EuclideanSpace.single_apply, Pi.single_apply]

theorem effective_euclidean_matrix_norm_of_vec {I : Type*} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) {d : ℝ} (hd : 0≤d)
    (hM : ∀ x, vectorTwoNorm (M *ᵥ x)≤d*vectorTwoNorm x) :
    ‖effectiveMatrixCLM M‖≤d := by
  apply ContinuousLinearMap.opNorm_le_bound _ hd
  intro x
  have h := hM (WithLp.equiv 2 (I→ℝ) x)
  simpa only [vectorTwoNorm, EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs,
    show ∀ i, (WithLp.equiv 2 (I→ℝ) x) i=x i from fun _=>rfl,
    show ∀ i, (M *ᵥ WithLp.equiv 2 (I→ℝ) x) i=(effectiveMatrixCLM M) x i
      from fun _=>rfl] using h

theorem effective_physical_weighted_link_discrepancy
    (g : Graph) (os : Finset Offer) (hw : ∀ a∈os, Eligible g a)
    (hpool : ∀ a, Eligible g a → a∈os) (hsorted : ∀ e∈g.toFinset, e.1<e.2)
    (D : ℝ) (hD : 0<D) (u : GraphVertex g) (x y : effectivePhysicalSpoke g u → effectivePhysicalSpoke g u → ℝ)
    {ε H : ℝ} (hε : 0≤ε) (hε₁ : ε≤1) (hH : 0≤H)
    (hRow : ∀ i, ∑ j,effectivePhysicalLink g u D i j≤H)
    (hCol : ∀ j, ∑ i,effectivePhysicalLink g u D i j≤H)
    (hx : ∀ i j,|x i j-1|≤ε) (hy : ∀ i j,|y i j-1|≤ε) :
    ‖effectiveMatrixCLM (I := effectivePhysicalSpoke g u) (effectiveWeightedLink (effectivePhysicalLink g u D) x y -
        flatLinkMatrix)‖ ≤
      ‖localLinkDiscrepancy (physicalTransition g os hw D) (graphLeft g) (graphRight g) u‖
        + 3*ε*H := by
  classical
  let A := effectiveMatrixCLM (effectiveWeightedLink (effectivePhysicalLink g u D) x y)
  let B := effectiveMatrixCLM (effectivePhysicalLink g u D)
  let P := effectiveMatrixCLM (flatLinkMatrix :
    Matrix (effectivePhysicalSpoke g u) (effectivePhysicalSpoke g u) ℝ)
  have hAB : ‖A-B‖≤3*ε*H := by
    apply effective_weighted_link_op_perturbation A B x y hε hε₁ hH
    · intro i j
      rw [effective_euclidean_matrix_entry]
      unfold effectivePhysicalLink
      split <;> positivity
    · simpa only [B,effective_euclidean_matrix_entry] using hRow
    · simpa only [B,effective_euclidean_matrix_entry] using hCol
    · exact hx
    · exact hy
    · intro i j
      simp [A,B,effective_euclidean_matrix_entry,effectiveWeightedLink]
  have hBP : ‖B-P‖≤‖localLinkDiscrepancy (physicalTransition g os hw D) (graphLeft g) (graphRight g) u‖ := by
    rw [show B-P=effectiveMatrixCLM (effectivePhysicalLink g u D-flatLinkMatrix) by simp [B,P]]
    exact effective_euclidean_matrix_norm_of_vec _ (norm_nonneg _)
      (effective_physical_star_discrepancy g os hw hpool hsorted D u)
  rw [map_sub]
  change ‖A-P‖≤_
  exact (norm_sub_le_norm_sub_add_norm_sub A B P).trans (by linarith)

#print axioms effective_physical_weighted_link_discrepancy
end
end JSP960.TrueFourCycle
