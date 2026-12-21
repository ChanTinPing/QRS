module

public import Response.SAT.Kernel
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Spectrum
@[expose] public section
open Real Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Response.SAT.Reflection
open Disk

variable {ι : Type} [Fintype ι] {K : ι → ι → ℝ}

theorem vectors (hs : ∀ i j, K i j = K j i) (hp : Positive K) :
    ∃ (m : ℕ) (v : ι → EuclideanSpace ℝ (Fin m)), ∀ i j, ⟪v i,v j⟫ = K i j := by
  let M := Matrix.of K
  have hm : M.PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
    · ext i j
      simp only [conjTranspose_apply,M,of_apply,star_trivial]
      exact hs j i
    intro c
    simpa only [M,mulVec,dotProduct,of_apply,Pi.star_apply,star_trivial,
      Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc] using hp c
  obtain ⟨m,v,hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hm
  refine ⟨m,fun i => WithLp.toLp 2 (fun j => v j i),?_⟩
  intro i j
  have h := congrArg (fun A : Matrix ι ι ℝ => A j i) hv
  simpa only [M,of_apply,Matrix.sum_apply,vecMulVec_apply,Pi.star_apply,star_trivial,
    EuclideanSpace.inner_eq_star_dotProduct,WithLp.ofLp_toLp,dotProduct,hs i j] using h.symm

end Response.SAT.Reflection
