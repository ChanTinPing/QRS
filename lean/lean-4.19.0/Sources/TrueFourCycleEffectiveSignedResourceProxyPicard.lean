module

public import TrueFourCycleEffectiveSignedResourceProxyEndpoint
public import Mathlib.Analysis.ODE.ExistUnique
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Metric
open scoped Classical NNReal
noncomputable section

/-- Global-in-window Picard existence under a uniform cap and Lipschitz
constant. The radius is the cap times the whole time span; no small-time
condition on the Lipschitz constant is required. -/
theorem effective_proxy_bounded_picard {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (F : ℝ→E→E) (x₀ : E) {S C : ℝ} {L : ℝ≥0}
    (hS : 0≤S) (hC : 0≤C)
    (hLip : ∀ t∈Icc 0 S,LipschitzWith L (F t))
    (hTime : ∀ x,ContinuousOn (fun t=>F t x) (Icc 0 S))
    (hBound : ∀ t∈Icc 0 S,∀ x,‖F t x‖≤C) :
    ∃ x : ℝ→E, x 0=x₀ ∧ ContinuousOn x (Icc 0 S) ∧
      (∀ t∈Icc 0 S,HasDerivWithinAt x (F t (x t)) (Icc 0 S) t) ∧
      ∀ t∈Ioo 0 S,HasDerivAt x (F t (x t)) t := by
  let start : Icc (0 : ℝ) S := ⟨0, le_rfl, hS⟩
  let cap : ℝ≥0 := ⟨C, hC⟩
  let radius : ℝ≥0 := ⟨C * S, mul_nonneg hC hS⟩
  have h : IsPicardLindelof F start x₀ radius 0 cap L := by
    refine ⟨fun t ht => (hLip t ht).lipschitzOnWith,
      fun x _ => hTime x, fun t ht x _ => hBound t ht x, ?_⟩
    change C * max (S - 0) (0 - 0) ≤ C * S - 0
    simp only [sub_zero,max_eq_left hS,le_refl]
  obtain ⟨x,hx₀,hx⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨x,hx₀,(fun t ht=>(hx t ht).continuousWithinAt),hx,?_⟩
  intro t ht
  exact (hx t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)

def effectiveProxyClip (lo hi x : ℝ) : ℝ := max lo (min hi x)

theorem effective_proxy_clip_lipschitz (lo hi : ℝ) : LipschitzWith 1 (effectiveProxyClip lo hi) := by
  change LipschitzWith 1 (fun x : ℝ => max lo (min hi x))
  simpa only [id_eq,min_comm,max_eq_right zero_le_one] using
    (LipschitzWith.const lo).max ((LipschitzWith.id : LipschitzWith 1 (id : ℝ→ℝ)).min_const hi)

theorem effective_proxy_clip_bounds {lo hi x : ℝ} (h : lo≤hi) :
    lo≤effectiveProxyClip lo hi x ∧ effectiveProxyClip lo hi x≤hi :=
  ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

theorem effective_proxy_clip_id {lo hi x : ℝ} (h₁ : lo≤x) (h₂ : x≤hi) :
    effectiveProxyClip lo hi x=x := by unfold effectiveProxyClip; rw [min_eq_right h₂,max_eq_right h₁]

theorem effective_proxy_clip_division_lipschitz {a b d e M : ℝ} (hd : 1/2≤d) (he : 1/2≤e)
    (hM : 0≤M) (hb : |b|≤M) :
    |a/d-b/e|≤2*|a-b|+4*M*|d-e| := by
  have hd₁ : 0<d := by linarith
  have he₁ : 0<e := by linarith
  have hpart : |(a-b)/d|≤2*|a-b| := by
    rw [abs_div,abs_of_pos hd₁]
    exact (div_le_iff₀ hd₁).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hd (by positivity : 0≤2*|a-b|)])
  have hD : 1/4≤d*e := by nlinarith only [mul_le_mul hd he (by norm_num) hd₁.le]
  have hprod : |b*((e-d)/(d*e))|≤4*M*|d-e| := by
    rw [abs_mul,abs_div,abs_of_pos (mul_pos hd₁ he₁),abs_sub_comm e d]
    have hdif : |d-e|/(d*e)≤4*|d-e| := by
      exact (div_le_iff₀ (mul_pos hd₁ he₁)).mpr
        (by nlinarith only [mul_le_mul_of_nonneg_left hD (by positivity : 0≤4*|d-e|)])
    exact (mul_le_mul hb hdif (by positivity) hM).trans_eq (by ring)
  rw [show a/d-b/e=(a-b)/d+b*((e-d)/(d*e)) by field_simp [hd₁.ne',he₁.ne']; ring]
  exact (abs_add_le _ _).trans (add_le_add hpart hprod)

#print axioms effective_proxy_bounded_picard
#print axioms effective_proxy_clip_division_lipschitz
end
end JSP960.TrueFourCycle
