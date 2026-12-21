module

public import Response.Regular.MeanCells
public import Response.Regular.ShortMark
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C]

theorem star_sum_extend (a : Labels C) (f g : Finset (Option C) → Finset (Option C) → ℝ)
    (n : ∀ I J, 0 ≤ g I J)
    (le : ∀ I ∈ starSets a.1, ∀ J ∈ starSets a.2, f I J ≤ g I J) :
    (∑ I ∈ starSets a.1, ∑ J ∈ starSets a.2, f I J) ≤
      ∑ I ∈ (hardSet C).powerset, ∑ J ∈ (hardSet C).powerset, g I J := by
  have sub (c : Option C) : starSets c ⊆ (hardSet C).powerset :=
    fun _ h => Finset.mem_powerset.mpr ((star_set_bounds c h).1.trans (Finset.erase_subset _ _))
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (sub a.1)
    (fun I _ _ => Finset.sum_nonneg fun J _ => n I J))
  refine Finset.sum_le_sum fun I i => ?_
  exact (Finset.sum_le_sum (le I i)).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (sub a.2) (fun J _ _ => n I J))

theorem short_sum (p : ℝ) (d : ℕ) (T : Labels C → Labels C → ℝ) (a : Labels C)
    (z : ℝ) {M ρ y b h : ℝ} (hm : 1 ≤ M) (hy : 0 ≤ y) (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (hn : 0 ≤ h) (q : ℕ)
    (good : RegularInput a (bareInput p T a z) b h)
    (rate : 2*M*exp 1 * exp (-((d+1:ℕ):ℝ)*(b-(q:ℝ)/4*h)) ≤ y*ρ)
    (P Q : Finset (Option C) → Finset (Option C) → ℝ)
    (bound : ∀ I ∈ starSets a.1, ∀ J ∈ starSets a.2,
      bareGradient p T a I J ≤ P I J ∧ pinGradient p T a M I J ≤ Q I J) :
    let S := hardSet C
    let E := subMean S S y (shortSq q P)
    let D := subMean S S y (shortSq q Q)
    (∑ I ∈ starSets a.1, ∑ J ∈ starSets a.2,
      if I.card+J.card ≤ q then refinedCost p d T a z M I J else 0) ≤
      exp 2*((d+1:ℕ):ℝ)^2 * ρ^(pairDegree a) * (E + ρ^2 * D) := by
  intro S E D
  let F := shortSq q P
  let G := shortSq q Q
  let L := exp 2*((d+1:ℕ):ℝ)^2 * ρ^(pairDegree a)
  have n (I J : Finset (Option C)) : 0 ≤ L * (y^(I.card+J.card) * (F I J + ρ^2 * G I J)) := by
    unfold F G L shortSq
    split <;> positivity
  change _ ≤ L * (subMean S S y F + ρ^2 * subMean S S y G)
  rw [← subMean_mul,← subMean_add]
  unfold subMean
  simp only [Finset.mul_sum]
  refine star_sum_extend a _ _ n ?_
  intro I i J j
  unfold F G shortSq
  split
  next few =>
    obtain ⟨l,r⟩ := bound I i J j
    refine (short_mark p d T a z hm hy lo hi hn q good rate i j few).trans ?_
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hy _))
      (by positivity)
    exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) l _) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (charge_nonneg _ _ _ _ _ hm) r _) (sq_nonneg _))
  next => simp

end Response.Regular
