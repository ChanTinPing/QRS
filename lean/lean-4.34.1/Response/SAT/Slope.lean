module

public import Response.SAT.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Group.Tannery
@[expose] public section
open Real Filter
open scoped Topology
noncomputable section
namespace Response.SAT

theorem series_right {ι : Type} {f g : ι → ℝ → ℝ} {M : ι → ℝ}
    {F : ℝ → ℝ} {D : ℝ}
    (hM : Summable M)
    (hd : ∀ i x, x ∈ segment → HasDerivWithinAt (f i) (g i x) segment x)
    (hb : ∀ i x, x ∈ segment → ‖g i x‖ ≤ M i)
    (hs : ∀ x ∈ segment, HasSum (fun i => f i x) (F x))
    (hg : HasSum (fun i => g i 0) D) :
    HasDerivWithinAt F D (Set.Ioi 0) 0 := by
  have h0 : (0:ℝ) ∈ segment := by simp [segment]
  have hv : ∀ᶠ v in 𝓝[>] (0:ℝ), v ∈ Set.Ioc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))]
      with v h h'
    exact ⟨h,le_of_lt h'⟩
  let q := fun v i => slope (f i) 0 v
  have ht (i : ι) : Tendsto (fun v => q v i) (𝓝[>] 0) (𝓝 (g i 0)) := by
    rw [← hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Set.Ioi 0)]
    exact (hd i 0 h0).mono_of_mem_nhdsWithin (hv.mono fun _ h => ⟨h.1.le,h.2⟩)
  have hq : ∀ᶠ v in 𝓝[>] (0:ℝ), ∀ i, ‖q v i‖ ≤ M i := by
    filter_upwards [hv] with v h
    intro i
    have he := norm_image_sub_le_of_norm_deriv_le_segment' (hd i)
      (fun x hx => hb i x (Set.Ico_subset_Icc_self hx)) v ⟨h.1.le,h.2⟩
    rw [show q v i = _ from slope_def_field _ _ _,norm_div,sub_zero,Real.norm_of_nonneg h.1.le]
    rw [sub_zero] at he
    exact (div_le_iff₀ h.1).mpr he
  apply (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mpr
  rw [← hg.tsum_eq]
  apply (tendsto_tsum_of_dominated_convergence hM ht hq).congr'
  filter_upwards [hv] with v h
  simpa only [q,slope_def_field] using (((hs v ⟨h.1.le,h.2⟩).sub (hs 0 h0)).div_const (v-0)).tsum_eq
end Response.SAT
