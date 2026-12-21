module

public import BookPrivateCavityBFLForwardTrueMode
public import CriticalQueryTrueResidualForestNativeRayleighRMS
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset BookPrivateCavity
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

theorem forest_max_rayleigh_exists (A : V→V→ℝ) (hSym : ∀ x y,A x y=A y x) :
    ∃ lam : ℝ,∃ φ : V→ℝ,
      forestSq univ φ=1 ∧
      forestKernelApply univ A φ=(fun x=>lam*φ x) ∧
      ∀ f : V→ℝ,forestRayleighNumerator univ A f≤lam*forestSq univ f := by
  let op : EucOp V := (Matrix.toEuclideanLin (A : Matrix V V ℝ)).toContinuousLinearMap
  let emb : (V→ℝ) ≃ EuclideanSpace ℝ V := (WithLp.equiv 2 (V→ℝ)).symm
  have hOp (f : V→ℝ) : op (emb f)=emb (forestKernelApply univ A f) := by
    change Matrix.toEuclideanLin (A : Matrix V V ℝ) (emb f)=_
    rw [Matrix.toEuclideanLin_piLp_equiv_symm]
    rfl
  have hInner (f g : V→ℝ) : (inner (emb f) (emb g):ℝ)=forestInner univ f g := by
    change (inner ((WithLp.equiv 2 (V→ℝ)).symm f) ((WithLp.equiv 2 (V→ℝ)).symm g):ℝ)=_
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Equiv.apply_symm_apply,star_trivial,dotProduct,forestInner]
    apply sum_congr rfl
    intro x _
    ring
  have hNorm (f : V→ℝ) : ‖emb f‖^2=forestSq univ f := by
    rw [←real_inner_self_eq_norm_sq,hInner]
    unfold forestInner forestSq
    simp only [pow_two]
  have hS : cavitySymmetric op := by
    intro v w
    obtain ⟨f,rfl⟩:=emb.surjective v
    obtain ⟨g,rfl⟩:=emb.surjective w
    rw [hOp,hOp,hInner,hInner]
    exact (forest_inner_symmetric_kernel _ _ (fun x _ y _=>hSym x y) f g).symm
  obtain ⟨x⟩ := ‹Nonempty V›
  let u : EuclideanSpace ℝ V := EuclideanSpace.single x 1
  have hu : ‖u‖=1 := by simp [u]
  obtain ⟨z,lam,hz,he,hMax⟩ := symmetric_unit_rayleigh_top op hS u hu
  let φ := emb.symm z
  have hφ : emb φ=z := emb.apply_symm_apply z
  refine ⟨lam,φ,?_,?_,?_⟩
  · rw [←hNorm,hφ,hz,one_pow]
  · have he' : op (emb φ)=lam • emb φ := by simpa only [hφ] using he
    rw [hOp] at he'
    have hv (x : V) := congrArg (fun v : EuclideanSpace ℝ V=>v x) he'
    funext x
    exact hv x
  · intro f
    have h := hMax (emb f)
    rw [hNorm,hOp,hInner] at h
    exact h

#print axioms forest_max_rayleigh_exists
end
end JSP960.CriticalQuery.FixedSample

