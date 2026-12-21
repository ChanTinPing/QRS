module

public import Response.SAT.Vectors
@[expose] public section
open Real
open scoped RealInnerProductSpace
noncomputable section
namespace Response.SAT.Reflection
open Disk
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Diagonalize the compressed shift. Only the first family needs to span. -/
theorem compress (x y : ι → E) (hs : ∀ i j, ⟪y i,x j⟫ = ⟪x i,y j⟫) :
    ∃ (m : ℕ) (q : Fin m → ℝ) (c : Fin m → E → ℝ),
      (∀ l i, c l (y i) = q l*c l (x i)) ∧
      (∀ i z, ∑ l, c l (x i)*c l z = ⟪x i,z⟫) ∧
      (∀ z, ∑ l, c l z ^ 2 ≤ ⟪z,z⟫) := by
  classical
  let X := Fintype.linearCombination ℝ x
  let Y := Fintype.linearCombination ℝ y
  let U := LinearMap.range X
  have he (a b : ι → ℝ) : ⟪Y a,X b⟫ = ⟪X a,Y b⟫ := by
    simp only [X,Y,Fintype.linearCombination_apply,sum_inner,inner_sum,
      real_inner_smul_left,real_inner_smul_right,hs]
  obtain ⟨g,hg⟩ := X.rangeRestrict.exists_rightInverse_of_surjective X.range_rangeRestrict
  have hi (u : U) : X (g u) = (u:E) :=
    congrArg Subtype.val (LinearMap.congr_fun hg u)
  let T : U →ₗ[ℝ] U := U.orthogonalProjectionOnto.toLinearMap.comp (Y.comp g)
  have heq (u v : U) : ⟪T u,v⟫ = ⟪Y (g u),(v:E)⟫ :=
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right v _
  have ht : T.IsSymmetric := by
    intro u v
    rw [real_inner_comm (T v) u,heq,heq,← hi v,← hi u,he,real_inner_comm]
  let m := Module.finrank ℝ U
  let e := ht.eigenvectorBasis (show Module.finrank ℝ U = m from rfl)
  let q := ht.eigenvalues (show Module.finrank ℝ U = m from rfl)
  let c := fun l z => ⟪(e l : E),z⟫
  refine ⟨m,q,c,?_,?_,?_⟩
  · intro l i
    have hu := he (g (e l)) (Pi.single i (1:ℝ))
    rw [hi] at hu
    simp only [X,Y,Fintype.linearCombination_apply_single,one_smul] at hu
    have hx : x i ∈ U := ⟨Pi.single i 1,by simp [X,Fintype.linearCombination_apply_single]⟩
    have hz : T (e l) = q l • e l := ht.apply_eigenvectorBasis rfl l
    have hh := heq (e l) ⟨x i,hx⟩
    rw [hz,real_inner_smul_left] at hh
    exact hu.symm.trans hh.symm
  · intro i z
    have hx : x i ∈ U := ⟨Pi.single i 1,by simp [X,Fintype.linearCombination_apply_single]⟩
    have hu := e.sum_inner_mul_inner ⟨x i,hx⟩ (U.orthogonalProjectionOnto z)
    simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left] at hu
    simpa only [c,Submodule.coe_inner,real_inner_comm (x i)] using hu
  intro z
  have hu := e.sum_inner_mul_inner (U.orthogonalProjectionOnto z) (U.orthogonalProjectionOnto z)
  have hb : ⟪U.orthogonalProjectionOnto z,U.orthogonalProjectionOnto z⟫ ≤ ⟪z,z⟫ := by
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (U.norm_orthogonalProjectionOnto_apply_le z) _
  rw [← hu] at hb
  simpa only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,c,sq,real_inner_comm z] using hb
end Response.SAT.Reflection
