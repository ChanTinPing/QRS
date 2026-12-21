module

public import Response.Regular.RegularShort
public import Response.Regular.SetTail
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C]

theorem regular_sum {p : ℝ} (hp : 0 < p) (hl : p ≤ 1/2)
    (small : Fintype.card C*p < 1) (hq : q p (Fintype.card C) ≠ 0)
    (d : ℕ) (T : Labels C → Labels C → ℝ) (nt : ∀ i j, 0 ≤ T i j) (a : Labels C)
    (norm : ∑ x, letterBase p a x*T a x = 1)
    {z M ρ y b h u : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1)
    (hm : 1 ≤ M) (hy : 0 ≤ y) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (hn : 0 ≤ h) (hu : 1 ≤ u) (q n : ℕ) (cut : q+1 = 2*n)
    (good : RegularInput a (bareInput p T a z) b h)
    (rate : 2*M*exp 1 * exp (-((d+1:ℕ):ℝ)*(b-(q:ℝ)/4*h)) ≤ y*ρ) :
    let v := rowShift p T
    let A := baseMomentBound q y (v a)
    let B := mixedMomentBound q y v a
    let m := ((d+1:ℕ):ℝ)
    (∑ I ∈ starSets a.1, ∑ J ∈ starSets a.2, refinedCost p d T a z M I J) ≤
      exp 2*m^2 * ρ^(pairDegree a) * (A + ρ^2 * (2*(2^2*A + B))) +
      exp 2*(m*maskVariation p T a)^2 *
        (2 * exp ((Fintype.card C:ℝ)*(u*(1+2*M*exp 1)^2*exp (-m*b)))) / u^n := by
  intro v A B m
  have s := regular_short hp hl small hq d T a norm z hm hy lo hi hn q good rate
  have e := set_tail hp hl small hq hz.1 hz.2 T nt a norm hm hu d n good.2.2.1 good.2.2.2.1
  have w := (le_div_iff₀ (pow_pos (show 0 < u by linarith) n)).mpr
    ((mul_comm _ _).trans_le e)
  refine le_trans ?_ (add_le_add s w)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun J _ => ?_
  by_cases g : I.card+J.card ≤ q
  · rw [ite_eq_left g,ite_eq_right (show ¬ 2*n ≤ I.card+J.card by omega),add_zero]
  · rw [ite_eq_right g,ite_eq_left (show 2*n ≤ I.card+J.card by omega),zero_add]
    exact refined_le p T a z M I J

end Response.Regular
