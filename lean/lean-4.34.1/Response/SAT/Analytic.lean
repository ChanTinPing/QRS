module

public import Response.SAT.Poly
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
@[expose] public section
open MeasureTheory Polynomial Real Filter Finset
open scoped Topology
noncomputable section
namespace Response.SAT.Disk

variable {f : ℂ → ℂ} {R M δ ε : ℝ} {μ ν : Hits}

theorem avg_approx (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (hR : 1 < R)
    {P : ℂ[X]} (hP : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f z - P.eval z‖ < ε) (μ : Hits) :
    ‖avg μ f - avg μ P.eval‖ ≤ ε := by
  have hh (x : Hit) : ‖(x.val:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg x.property.1]
    exact x.property.2
  have hi : Continuous (fun x : Hit => f x.val) :=
    hf.continuousOn.comp_continuous (by fun_prop)
      (fun x => by simpa using (hh x).trans_lt hR)
  have hj : Continuous (fun x : Hit => P.eval (x.val:ℂ)) := P.continuous.comp (by fun_prop)
  rw [avg,avg,← integral_sub (hi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hj.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have h (x : Hit) : ‖f x.val - P.eval (x.val:ℂ)‖ ≤ ε := (hP _ (hh x)).le
  simpa using norm_integral_le_of_norm_le_const (μ := μ.toMeasure) (Eventually.of_forall h)

theorem Close.analytic (h : Close μ ν δ) (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hR : 1 < R) (hm : 0 ≤ M) (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ M) :
    ‖avg μ f - avg ν f‖ ≤ M*δ := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have hδ := h.1
  let e := ε/(δ+2)
  obtain ⟨P,hP⟩ := approximate hf hR (show 0 < e by unfold e; positivity)
  have hp : ‖avg μ P.eval - avg ν P.eval‖ ≤ (M+e)*δ := by
    apply h.poly _ (by unfold e; positivity)
    intro z hz
    have hh := hP z hz.le
    rw [norm_sub_rev] at hh
    linarith [norm_sub_norm_le (P.eval z) (f z),hb z hz]
  have he : (δ+2)*e = ε := mul_div_cancel₀ _ (by positivity : δ+2 ≠ 0)
  have hq := dist_triangle (avg μ f) (avg μ P.eval) (avg ν f)
  have hr := dist_triangle (avg μ P.eval) (avg ν P.eval) (avg ν f)
  simp only [dist_eq_norm] at hq hr
  rw [norm_sub_rev (avg ν P.eval)] at hr
  linarith only [he,hp,hq,hr,avg_approx hf hR hP μ,avg_approx hf hR hP ν]
theorem Close.disk (h : Close μ ν δ) (hf : ∀ z, ‖z‖ ≤ 1 → AnalyticAt ℂ f z)
    (hm : 0 ≤ M) (hb : ∀ z, ‖z‖ < 1 → ‖f z‖ ≤ M) :
    ‖avg μ f - avg ν f‖ ≤ M*δ := by
  have ha : Metric.closedBall (0:ℂ) 1 ⊆ {x | AnalyticAt ℂ f x} :=
    fun z hz => hf z (by simpa using hz)
  obtain ⟨r,hr,ht⟩ := (isCompact_closedBall (0:ℂ) 1).exists_thickening_subset_open
    (isOpen_analyticAt ℂ f) ha
  rw [thickening_closedBall hr zero_le_one] at ht
  apply h.analytic (R := r+1) (fun z hz =>
    (show AnalyticAt ℂ f z from ht hz).differentiableAt.differentiableWithinAt) (by linarith) hm
  intro z hz
  have hc : z ∈ closure (Metric.ball (0:ℂ) 1) := by
    rw [closure_ball _ one_ne_zero]; simpa using hz.le
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hc
  apply le_of_tendsto (show Tendsto (fun u => ‖f u‖) (𝓝[Metric.ball 0 1] z) (𝓝 ‖f z‖) from (hf z hz.le).continuousAt.norm.continuousWithinAt)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact hb x (by simpa using hx)
end Response.SAT.Disk
#print axioms Response.SAT.Disk.Close.disk
