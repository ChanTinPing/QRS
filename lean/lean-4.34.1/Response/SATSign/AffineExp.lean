module

public import Response.SATSign.Faces
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
@[expose] public section

/-! One exponential Taylor remainder serves both the selected-prior orbit
and all signed Schur row sums. Keep the signed affine dependence; only the
residual is bounded separately at each evaluation node. -/
namespace Response.SATSign

noncomputable def expResid (t z : ℝ) : ℝ := Real.exp z - Real.exp t * (1+z-t)

theorem expResid_nonneg (t z : ℝ) : 0 ≤ expResid t z := by
  unfold expResid
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z-t)) (Real.exp_pos t).le
  rw [← Real.exp_add, show t+(z-t)=z by ring] at h
  linarith

theorem expResid_convex (t : ℝ) (s : Set ℝ) (hs : Convex ℝ s) :
    ConvexOn ℝ s (expResid t) := by
  refine ⟨hs,?_⟩
  intro x hx y hy a b ha hb hab
  have h := convexOn_exp.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  unfold expResid
  linear_combination h + (Real.exp t * (1-t)) * hab

theorem expResid_le_faces {t z l h : ℝ} (hz : z ∈ Set.Icc l h) :
    expResid t z ≤ max (expResid t l) (expResid t h) := by
  apply face_interval hz (c := 0) (by norm_num)
  · simp [expResid_convex t _ (convex_Icc _ _)]
  · left
    simp

/-- The affine part stays signed and exact. This only bounds the correction. -/
theorem exp_affine_residual {t z v g G e M l h : ℝ}
    (hg : 0 ≤ g) (ht : g ≤ Real.exp t) (ht' : Real.exp t ≤ G)
    (hz : z ∈ Set.Icc l h) (hev : |z-v| ≤ e) (hM : |1+z-t| ≤ M) :
    let q := g*e + (G-g)*M;
    -q ≤ Real.exp z - g*(1+v-t) ∧
    Real.exp z - g*(1+v-t) ≤ q+max (expResid t l) (expResid t h) := by
  dsimp
  have h₀ : 0 ≤ Real.exp t-g := sub_nonneg.mpr ht
  have h₁ := mul_le_mul (show Real.exp t-g ≤ G-g by linarith) hM (abs_nonneg _) (show 0 ≤ G-g by linarith)
  have h₁' : |(Real.exp t-g)*(1+z-t)| ≤ (G-g)*M := by
    rw [abs_mul, abs_of_nonneg h₀]
    exact h₁
  have h₂ : |g*(z-v)| ≤ g*e := by
    rw [abs_mul, abs_of_nonneg hg]
    exact mul_le_mul_of_nonneg_left hev hg
  have hh : Real.exp z-g*(1+v-t) =
      expResid t z + (Real.exp t-g)*(1+z-t) + g*(z-v) := by
    unfold expResid
    ring
  rw [hh]
  rcases abs_le.mp h₁' with ⟨h11,h12⟩
  rcases abs_le.mp h₂ with ⟨h21,h22⟩
  exact ⟨by linarith [expResid_nonneg t z], by linarith [expResid_le_faces (t := t) hz]⟩

end Response.SATSign
