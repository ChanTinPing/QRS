module

public import SpinChain
public import Mathlib.Probability.Independence.InfinitePi
@[expose] public section

/-!
# Site permutations of an upper-triangular Gaussian spin system

The configuration and noise move together. Sorting each unordered pair
preserves the active triangle, including when a rotation crosses the cut.
The unused coordinates are permuted as well.
-/

namespace Transitive
open MeasureTheory ProbabilityTheory FiniteField GaussianFloor SpinChain
noncomputable section

variable {L : ℕ}

abbrev Pair (L : ℕ) := Spin L × Spin L

def permute (π : Equiv.Perm (Fin L)) : Equiv.Perm (Spin L) where
  toFun x := fun i => x (π i)
  invFun x := fun i => x (π.symm i)
  left_inv x := by ext; simp
  right_inv x := by ext; simp

def replicas (π : Equiv.Perm (Fin L)) : Equiv.Perm (Pair L) :=
  Equiv.prodCongr (permute π) (permute π)

theorem sign_map (π : Equiv.Perm (Fin L)) (x : Spin L) (i : Fin L) :
    sign (permute π x) i = sign x (π i) := by
  rw [sign, sign, dite_eq_left i.isLt, dite_eq_left (π i).isLt]
  rfl

theorem site_map (π : Equiv.Perm (Fin L)) (x : Pair L) (i : Fin L) :
    site (replicas π x) i = site x (π i) := by
  change sign (permute π x.1) i * sign (permute π x.2) i = _
  rw [sign_map, sign_map]; rfl

def move (π : Equiv.Perm (Fin L)) (e : Edge L) : Edge L :=
  let i := π e.1
  let j := π e.2
  if e.1 < e.2 then (min i j, max i j) else (max i j, min i j)

private theorem undo (π : Equiv.Perm (Fin L)) : Function.LeftInverse (move π.symm) (move π) := by
  rintro ⟨i,j⟩
  rcases lt_trichotomy i j with h|h|h
  · rcases lt_or_gt_of_ne (π.injective.ne h.ne) with k|k
    · simp [move, h, k, min_eq_left k.le, max_eq_right k.le, min_eq_left h.le, max_eq_right h.le]
    · simp [move, h, k, min_eq_right k.le, max_eq_left k.le, min_eq_right h.le, max_eq_left h.le]
  · subst j; simp [move]
  · rcases lt_or_gt_of_ne (π.injective.ne h.ne) with k|k
    · simp [move, not_lt.mpr h.le, not_lt.mpr k.le, min_eq_right k.le, max_eq_left k.le,
        min_eq_right h.le, max_eq_left h.le]
    · simp [move, not_lt.mpr h.le, not_lt.mpr k.le, min_eq_left k.le, max_eq_right k.le,
        min_eq_left h.le, max_eq_right h.le]

def edgePerm (π : Equiv.Perm (Fin L)) : Equiv.Perm (Edge L) where
  toFun := move π
  invFun := move π.symm
  left_inv := undo π
  right_inv := undo π.symm

theorem upper (π : Equiv.Perm (Fin L)) (e : Edge L) :
    (move π e).1 < (move π e).2 ↔ e.1 < e.2 := by
  by_cases h : e.1 < e.2
  · rcases lt_or_gt_of_ne (π.injective.ne h.ne) with k|k
    · simp [move, h, k, min_eq_left k.le, max_eq_right k.le]
    · simp [move, h, k, min_eq_right k.le, max_eq_left k.le]
  · simp only [move, iff_false_intro h, iff_false]
    exact not_lt.mpr ((min_le_left _ _).trans (le_max_left _ _))

theorem bond_map (π : Equiv.Perm (Fin L)) (x : Spin L) (e : Edge L) :
    bond (permute π x) e = bond x (move π e) := by
  rw [bond, sign_map, sign_map, bond]
  rcases le_total (π e.1) (π e.2) with h|h
  · simp only [move, min_eq_left h, max_eq_right h]
    split <;> simp [mul_comm]
  · simp only [move, min_eq_right h, max_eq_left h]
    split <;> simp [mul_comm]

theorem noise (π : Equiv.Perm (Fin L)) :
    MeasurePreserving (fun g : Edge L → ℝ => fun e => g (move π e))
      (std (Edge L)) (std (Edge L)) := by
  refine ⟨by fun_prop, ?_⟩
  unfold std GaussianMeasure.product
  rw [← Measure.infinitePi_eq_pi]
  exact Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Edge L => gaussianReal 0 1) (edgePerm π).injective

def gibbs (c g : Edge L → ℝ) := tilt (fun _ => 1) bond 1 (diag c g)

theorem gibbs_map {π : Equiv.Perm (Fin L)} {c : Edge L → ℝ}
    (hc : ∀ e, c (move π e) = c e) (g : Edge L → ℝ) (x : Spin L) :
    gibbs c (fun e => g (move π e)) (permute π x) = gibbs c g x := by
  let F (z : Edge L → ℝ) (s : Spin L) := ∑ e, diag c z e * bond s e
  have he (s : Spin L) : F (fun e => g (move π e)) (permute π s) = F g s := by
    unfold F
    conv_rhs => rw [← Equiv.sum_comp (edgePerm π)]
    exact Finset.sum_congr rfl fun e _ => by
      change _ = diag c g (move π e) * bond s (move π e)
      rw [diag_apply, diag_apply, hc, bond_map]
  let p := fun _ : Spin L => (1 : ℝ)
  change Covariance.law p (F _) 1 (permute π x) = Covariance.law p (F g) 1 x
  unfold Covariance.law Covariance.norm
  conv_lhs => arg 2; rw [← Equiv.sum_comp (permute π)]
  simp only [Covariance.ray, he, p]

/-- Full equality in law, for arbitrary observables on both configurations. -/
theorem symmetry {π : Equiv.Perm (Fin L)} {c : Edge L → ℝ}
    (hc : ∀ e, c (move π e) = c e) (f : Pair L → ℝ) :
    annealed (fun _ => 1) bond c f =
    annealed (fun _ => 1) bond c (fun z => f (replicas π z)) := by
  let F (g : Edge L → ℝ) := pair (gibbs c g) f
  have hm : Measurable F :=
    (pair_measurable (fun _ => 1) bond f).comp (diag c).continuous.measurable
  have hn := noise π
  change (∫ g, F g ∂std (Edge L)) = _
  conv_lhs => rw [← hn.map_eq, integral_map hn.measurable.aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun g => ?_)
  simp only [F, pair, Covariance.mean]
  conv_lhs => rw [← Equiv.sum_comp (replicas π)]
  refine Finset.sum_congr rfl fun z _ => ?_
  change gibbs c _ (permute π z.1) * gibbs c _ (permute π z.2) * _ = _
  rw [gibbs_map hc, gibbs_map hc]
  rfl

end
end Transitive
