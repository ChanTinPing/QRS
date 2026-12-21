module

public import Response.ER.EdgeOrth
@[expose] public section
open Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Response.ER.Branching
variable {E R : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup R] [InnerProductSpace ℝ R]

/-- Each slot evaluation is zero when the slot does not exist.
The pairing and norm bounds follow from the degree-biased edge law for two test functions. -/
structure Across (I : Type*) [Fintype I] (x p : E) (f : R) where
  slot : I → R
  cross : ∀ i j, i ≠ j → ⟪slot i,slot j⟫ = 0
  pair : ∑ i, ⟪f,slot i⟫ = ⟪x,p⟫
  squares : ∑ i, ‖slot i‖^2 ≤ ‖p‖^2

theorem Across.estimate {I : Type*} [Fintype I] {x p : E} {f : R}
    (a : Across I x p f) (hp : ⟪x,p⟫ = ‖p‖^2) : ‖p‖ ≤ ‖f‖ := by
  have h : ‖∑ i, a.slot i‖^2 ≤ ‖p‖^2 := by
    rw [← real_inner_self_eq_norm_sq,diagonal _ _ a.cross]
    simpa only [real_inner_self_eq_norm_sq] using
      (show ∑ i, ⟪a.slot i,a.slot i⟫ ≤ ‖p‖^2 by
        simp only [real_inner_self_eq_norm_sq]; exact a.squares)
  have hl : ‖∑ i, a.slot i‖ ≤ ‖p‖ := by nlinarith [norm_nonneg p]
  have ht := (abs_real_inner_le_norm f (∑ i, a.slot i)).trans
    (mul_le_mul_of_nonneg_left hl (norm_nonneg f))
  rw [inner_sum,a.pair,hp,abs_of_nonneg (sq_nonneg _)] at ht
  nlinarith [norm_nonneg f]

/-- The two groups are the first and second arrows of the alternating
filtration. The first arrow acts on the left half-tree. -/
theorem alternate {I J : Type*} [Fintype I] [Fintype J] {f g : R} {x y p q : E} {K : ℝ}
    (hx : ‖x‖^2 ≤ K*‖f‖^2) (hy : ‖y‖^2 ≤ K*‖g‖^2)
    (left : Across I x p f) (right : Across J y q g)
    (hp : ⟪x-p,p⟫ = 0) (hq : ⟪y-q,q⟫ = 0) (h : ⟪x-p,y-q⟫ = 0) :
    |⟪x,y⟫| ≤ 2*√K*‖f‖*‖g‖ := by
  rw [inner_sub_left,real_inner_self_eq_norm_sq,sub_eq_zero] at hp hq
  apply split_bound _ _ (left.estimate hp) (right.estimate hq) h hp
  · simpa [sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)] using sqrt_le_sqrt hx
  simpa [sqrt_mul' _ (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)] using sqrt_le_sqrt hy
end Response.ER.Branching
