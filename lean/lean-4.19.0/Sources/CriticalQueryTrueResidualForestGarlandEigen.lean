module

public import CriticalQueryTrueResidualForestLiftPairCentered
public import Mathlib.LinearAlgebra.Matrix.Spectrum
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset Matrix
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Spectral step in the weighted Garland descent. The hypothesis
restricts only the potentially positive eigenvectors; it can be
discharged by the Markov maximum principle on each connected link. -/
theorem forest_symmetric_no_positive_form_of_squared (A : Matrix V V ℝ)
    (hA : A.IsHermitian)
    (hSq : ∀ f : V→ℝ, f ⬝ᵥ (A *ᵥ f)≤(A *ᵥ f) ⬝ᵥ (A *ᵥ f))
    (hUnit : ∀ (f : V→ℝ) (t : ℝ), f≠0 → 0<t → A *ᵥ f=t • f → t<1)
    (f : V→ℝ) : f ⬝ᵥ (A *ᵥ f)≤0 := by
  have hEig (i : V) : hA.eigenvalues i≤0 := by
    by_contra! h
    let v : V→ℝ := ⇑(hA.eigenvectorBasis i)
    let t := hA.eigenvalues i
    have he : A *ᵥ v=t • v := hA.mulVec_eigenvectorBasis i
    have hv : v≠0 := by
      intro hz
      apply hA.eigenvectorBasis.orthonormal.ne_zero i
      exact PiLp.ext (fun x=>congrFun hz x)
    have hn : 0<v ⬝ᵥ v := by
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
      change v j≠0 at hj
      exact (sq_pos_of_ne_zero hj).trans_le (by
        unfold dotProduct
        simp only [pow_two]
        exact single_le_sum (fun k _=>mul_self_nonneg (v k)) (mem_univ j))
    have ht := hUnit v t hv h he
    have hM := hSq v
    rw [he,dotProduct_smul,smul_dotProduct,dotProduct_smul] at hM
    simp only [smul_eq_mul] at hM
    have hp : 0<t*(1-t)*(v ⬝ᵥ v) := by exact mul_pos (mul_pos h (sub_pos.mpr ht)) hn
    nlinarith only [hM,hp]
  let U := (hA.eigenvectorUnitary : Matrix V V ℝ)
  let D := diagonal (RCLike.ofReal ∘ hA.eigenvalues : V→ℝ)
  have hE : A=U*D*star U := hA.spectral_theorem
  have hReal : star U=Uᵀ := by ext i j; rfl
  rw [hE,←mulVec_mulVec,←mulVec_mulVec,hReal,mulVec_transpose,dotProduct_mulVec]
  let g := f ᵥ* U
  change g ⬝ᵥ (D *ᵥ g)≤0
  unfold dotProduct
  simp_rw [D,mulVec_diagonal]
  apply sum_nonpos
  intro i _
  have hEigi := hEig i
  have hA' : (RCLike.ofReal (hA.eigenvalues i):ℝ)=hA.eigenvalues i := rfl
  dsimp only [Function.comp_apply]
  rw [hA']
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg hEigi (sq_nonneg (g i))]

end
end JSP960.CriticalQuery.Predictable
