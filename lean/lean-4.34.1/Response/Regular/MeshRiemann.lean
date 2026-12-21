module

public import Response.Regular.MeshBell
@[expose] public section

open Finset Filter Topology Real MeasureTheory
open scoped Classical
noncomputable section
namespace Response.Regular.Mesh
variable {J : Type} [Fintype J] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {w : ι → ℝ} {K c : ℝ}

theorem riemann (hw : ∀ᶠ i in l, 0 < w i) (small : Tendsto w l (𝓝 0)) (a : ι → J → ℝ)
    (s : ι → Finset (J → ℤ)) (f : ι → (J → ℤ) → ℝ) (g : (J → ℝ) → ℝ)
    (hk : 0 ≤ K) (hc : 0 < c)
    (bound : ∀ᶠ i in l, ∀ j ∈ s i, |f i j| ≤ K * bell c (point (w i) (a i) j))
    (local_limit : ∀ j : ι → J → ℤ, ∀ x : J → ℝ,
      Tendsto (fun i => point (w i) (a i) (j i)) l (𝓝 x) →
      (∀ᶠ i in l, j i ∈ s i) ∧ Tendsto (fun i => f i (j i)) l (𝓝 (g x))) :
    Tendsto (fun i => (w i)^Fintype.card J * ∑ j ∈ s i, f i j) l (𝓝 (∫ x, g x)) := by
  let F := fun i => step (w i) (a i) (s i) (f i)
  let b := fun x : J → ℝ => K * (exp (c*Fintype.card J) * bell (c/2) x)
  have t : Integrable b := ((integrable_bell (J:=J) (show 0 < c/2 by positivity)).const_mul
    (exp (c*Fintype.card J))).const_mul K
  have meas : ∀ᶠ i in l, AEStronglyMeasurable (F i) volume := by
    refine Eventually.of_forall fun i => Integrable.aestronglyMeasurable ?_
    exact integrable_finsetSum (s i) (fun j _ => integrable (a i) j (f i j))
  have dom : ∀ᶠ i in l, ∀ᵐ x ∂volume, ‖F i x‖ ≤ b x := by
    filter_upwards [hw,small.eventually (gt_mem_nhds zero_lt_one),bound] with i hi wi h
    refine Eventually.of_forall fun x => ?_
    unfold F
    rw [evaluate _ hi,Real.norm_eq_abs]
    split
    next hmem => exact (h _ hmem).trans (mul_le_mul_of_nonneg_left (dominate hi wi.le hc _ _) hk)
    next => rw [abs_zero]; unfold b bell; positivity
  have lim : ∀ᵐ x ∂volume, Tendsto (fun i => F i x) l (𝓝 (g x)) := by
    refine Eventually.of_forall fun x => ?_
    obtain ⟨m,h⟩ := local_limit (fun i => index (w i) (a i) x) x (moving hw small a x)
    refine h.congr' ?_
    filter_upwards [hw,m] with i hi mem
    unfold F
    rw [evaluate _ hi,ite_eq_left mem]
  refine (tendsto_integral_filter_of_dominated_convergence b meas dom t lim).congr' ?_
  filter_upwards [hw] with i hi
  exact integrate (a i) hi _ _

end Response.Regular.Mesh
