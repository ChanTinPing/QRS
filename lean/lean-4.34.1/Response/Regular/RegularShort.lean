module

public import Response.Regular.SelectionMoments
public import Response.Regular.ShortSum
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C]

/-- All bounded-size selections in the actual star. No sum over slot marks,
pins or colour subsets remains. The norms on the right retain signs. -/
theorem regular_short {p : ℝ} (hp : 0 < p) (hl : p ≤ 1/2)
    (small : Fintype.card C*p < 1) (hq : q p (Fintype.card C) ≠ 0)
    (d : ℕ) (T : Labels C → Labels C → ℝ) (a : Labels C)
    (norm : ∑ x, letterBase p a x*T a x = 1)
    (z : ℝ) {M ρ y b h : ℝ} (hm : 1 ≤ M) (hy : 0 ≤ y) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (hn : 0 ≤ h) (q : ℕ)
    (good : RegularInput a (bareInput p T a z) b h)
    (rate : 2*M*exp 1 * exp (-((d+1:ℕ):ℝ)*(b-(q:ℝ)/4*h)) ≤ y*ρ) :
    let v := rowShift p T
    let A := baseMomentBound q y (v a)
    let B := mixedMomentBound q y v a
    (∑ I ∈ starSets a.1, ∑ J ∈ starSets a.2,
      if I.card+J.card ≤ q then refinedCost p d T a z M I J else 0) ≤
      exp 2*((d+1:ℕ):ℝ)^2 * ρ^(pairDegree a) * (A + ρ^2 * (2*(2^2*A + B))) := by
  intro v A B
  let P := directPrice (v a)
  let Q := fun I J => 2*P I J + changedPrice p T a I J
  refine (short_sum p d T a z hm hy lo hi hn q good rate P Q
    (fun _ i _ j => priced_gradients hp hl small hq T a norm hm i j)).trans ?_
  have e := short_direct hy q (v a)
  have r := short_add hy (short_mul hy 2 e) (short_changed hy q p T a)
  exact mul_le_mul_of_nonneg_left (add_le_add e (mul_le_mul_of_nonneg_left r
    (sq_nonneg _))) (by positivity)

end Response.Regular
