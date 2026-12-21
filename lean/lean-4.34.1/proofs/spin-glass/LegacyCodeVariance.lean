module

public import LegacyCodeDistance
@[expose] public section

/-! # The same Gaussian increment separation as in the comparison proof

Each differing path edge contributes exactly four to the increment
variance, independently of the exponent and of the distance convention.
-/

namespace LegacyCode
open MeasureTheory ProbabilityTheory SpinChain PriorCode FiniteField
noncomputable section

variable {L : ℕ}

theorem gaussian_square (a : Edge L → ℝ) :
    (∫ g, (∑ e, a e * g e)^2 ∂std (Edge L)) = ∑ e, (a e)^2 := by
  let X (e : Edge L) (t : ℝ) := a e * t
  let F (g : Edge L → ℝ) := ∑ e, a e * g e
  have h : ∀ e, MemLp (X e) 2 (gaussianReal 0 1) := by
    intro e
    exact (memLp_id_gaussianReal 2).const_mul _
  have he : F = ∑ e : Edge L, fun g : Edge L → ℝ => X e (g e) := by
    funext g
    rw [Finset.sum_apply]
  have hv : ProbabilityTheory.variance F (std (Edge L)) = ∑ e, (a e)^2 := by
    rw [he]
    refine (variance_sum_pi (μ := fun _ => gaussianReal 0 1) h).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    change ProbabilityTheory.variance (fun t : ℝ => a i * id t) (gaussianReal 0 1) = _
    rw [variance_const_mul, variance_id_gaussianReal]
    simp
  have hz : (∫ g, F g ∂std (Edge L)) = 0 := by
    unfold F
    rw [integral_finsetSum _ (fun i _ => (integral_coordinate i).const_mul _)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_const_mul]
    have hp := measurePreserving_eval (fun _ : Edge L => gaussianReal 0 1) i
    have hi : (∫ g : Edge L → ℝ, g i ∂std (Edge L)) = 0 := by
      have hh := integral_map (μ := Measure.pi (fun _ : Edge L => gaussianReal 0 1)) (f := id) hp.measurable.aemeasurable
        measurable_id.aestronglyMeasurable
      simp only [hp.map_eq, id_eq, integral_id_gaussianReal] at hh
      exact hh.symm
    rw [hi,mul_zero]
  rw [variance_eq_integral (by apply Measurable.aemeasurable; unfold F; fun_prop),hz] at hv
  simpa only [sub_zero] using hv

theorem energy_square (x : Spin L) (per : Bool) {σ : ℝ} (hσ : 1/2 < σ) :
    (∫ g, (energy per σ g x)^2 ∂std (Edge L)) ≤ L * scale σ := by
  have he (g : Edge L → ℝ) : energy per σ g x =
      ∑ e, (alpha per σ e * bond x e) * g e := by
    rw [energy_expand]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [gaussian_square (fun e => alpha per σ e * bond x e)]
  simpa only [mul_pow, bond, ← sq_abs (SpinChain.sign _ _), abs_sign, one_pow, mul_one]
    using PriorCode.variance per hσ L

theorem edge_unit (i : Fin L) (hi : 0 < i.val) (per : Bool) (σ : ℝ) :
    alpha per σ (stepEdge i) = 1 := by
  have he : (stepEdge i).1 < (stepEdge i).2 := show i.val - 1 < i.val by omega
  have hd : SpinChain.dist per (stepEdge i) = 1 := by
    unfold SpinChain.dist stepEdge
    dsimp only
    split <;> omega
  rw [alpha,amplitude,ite_eq_left he,hd,Nat.cast_one,Real.one_rpow,one_mul]

theorem increments (x y : Spin L) (per : Bool) (σ : ℝ) :
    4 * ((different x y).card:ℝ) ≤
      ∫ g, (energy per σ g x - energy per σ g y)^2 ∂std (Edge L) := by
  let a (e : Edge L) := alpha per σ e * (bond x e - bond y e)
  have he (g : Edge L → ℝ) : energy per σ g x - energy per σ g y =
      ∑ e, a e * g e := by
    rw [energy_expand, energy_expand, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by unfold a; ring
  simp_rw [he]
  rw [gaussian_square]
  have hi : Function.Injective (stepEdge (L := L)) := fun _ _ h => congrArg Prod.snd h
  have hsub := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ((different x y).image stepEdge))
      (fun e _ _ => sq_nonneg (a e))
  refine le_trans ?_ hsub
  rw [Finset.sum_image hi.injOn]
  have hh (i) (hi : i ∈ different x y) : a (stepEdge i)^2 = 4 := by
    have ⟨hp,hb⟩ := (Finset.mem_filter.mp hi).2
    unfold a
    rw [edge_unit i hp,one_mul]
    have hv (z : Spin L) : bond z (stepEdge i) = 1 ∨ bond z (stepEdge i) = -1 := by
      rw [← step_sign z i hp]
      cases path z i <;> simp [signB]
    rcases hv x with hx|hx <;> rcases hv y with hy|hy
    · exact (hb (hx.trans hy.symm)).elim
    · rw [hx,hy]; norm_num
    · rw [hx,hy]; norm_num
    · exact (hb (hx.trans hy.symm)).elim
  rw [Finset.sum_congr rfl hh]
  simp [mul_comm]

theorem Design.energy_distance (D : Design L) {i j : Index L} (h : i ≠ j)
    (per : Bool) (σ : ℝ) :
    (L:ℝ)-1 ≤ ∫ g, (energy per σ g (D.word i) - energy per σ g (D.word j))^2
      ∂std (Edge L) := by
  refine le_trans ?_ (increments _ _ per σ)
  have hc := D.path_count h
  have hl : 1 ≤ L := by have := D.large; omega
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hl]
  exact_mod_cast hc

end
end LegacyCode
