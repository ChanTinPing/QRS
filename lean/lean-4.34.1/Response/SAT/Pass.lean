module

public import Response.SAT.Hit
public import Response.SAT.Walk
@[expose] public section
open MeasureTheory Complex
noncomputable section
namespace Response.SAT.Disk
open ER (Law)
variable {ι : Type} [Fintype ι] {c u v : ι → ℝ} {a b : Hit} {δ : ℝ} {ρ σ : Law}

def complement (x : Hit) : Hit := ⟨1-x.val,sub_nonneg.mpr x.property.2,
  sub_le_self _ x.property.1⟩
theorem complement_cont : Continuous complement := by unfold complement; fun_prop

def hits (ρ : Law) : Law :=
  ⟨ρ.toMeasure.map complement,by
    constructor
    rw [Measure.map_apply complement_cont.measurable MeasurableSet.univ]
    simp⟩

theorem hits_avg (ρ : Law) (F : ℂ → ℂ) (hF : Measurable F) :
    avg (hits ρ) F = ∫ x, F (1-x.val) ∂ρ.toMeasure := by
  have he : (hits ρ).toMeasure = ρ.toMeasure.map complement := rfl
  rw [avg,he,integral_map complement_cont.measurable.aemeasurable
    (show Measurable (fun x : Hit => F (x.val:ℂ)) by fun_prop).aestronglyMeasurable]
  simp only [complement,ofReal_sub,ofReal_one]

theorem response_meas {X : Type} [MeasurableSpace X] {A B : X → ℂ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun z => response c u v (A z) (B z)) := by
  unfold response quadratic kernel posTest wing ratio dn dc
  fun_prop

def action (c u v : ι → ℝ) (x y : Hit) := response c u v x.val y.val

theorem hit_left (hc : ∀ i, 0 ≤ c i) (hu : InRange u) (hv : InRange v)
    (hb : 0 < b.val) (h : Close (hits ρ) (hits σ) δ) :
    Dist ρ σ (fun x => action c u v x b) (8*stdNorm c u v*δ) := by
  intro a ha
  have hh := h.left hc hu hv ⟨ha,a.property.2⟩ ⟨hb,b.property.2⟩
  have hg := response_meas (c := c) (u := u) (v := v)
    (show Measurable (fun z : ℂ => (a.val:ℂ)*(1-z)) by fun_prop)
    (measurable_const (a := (b.val:ℂ)))
  rw [hits_avg _ _ hg,hits_avg _ _ hg] at hh
  simpa only [action,mult,sub_sub_cancel,ofReal_mul] using hh

theorem hit_right (hc : ∀ i, 0 ≤ c i) (hu : InRange u) (hv : InRange v)
    (ha : 0 < a.val) (h : Close (hits ρ) (hits σ) δ) :
    Dist ρ σ (action c u v a) ((4+64/9)*stdNorm c u v*δ) := by
  intro b hb
  have hh := h.right hc hu hv ⟨ha,a.property.2⟩ ⟨hb,b.property.2⟩
  have hg := response_meas (c := c) (u := u) (v := v)
    (measurable_const (a := (a.val:ℂ)))
    (show Measurable (fun z : ℂ => (b.val:ℂ)*(1-z)) by fun_prop)
  rw [hits_avg _ _ hg,hits_avg _ _ hg] at hh
  simpa only [action,mult,sub_sub_cancel,ofReal_mul] using hh
theorem slice_cont {F : ℂ → ℂ} (h : ∀ z, ‖z‖ ≤ 1 → AnalyticAt ℂ F z) :
    Continuous (fun x : Hit => F (1 - (x.val:ℂ))) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have he : ‖1-(x.val:ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr x.property.2)]
    exact sub_le_self _ x.property.1
  exact (h _ he).continuousAt.comp (f := fun x : Hit => 1-(x.val:ℂ)) (by fun_prop)

theorem left_cont (c : ι → ℝ) (hu : InRange u) (hv : InRange v) (hb : 0 < b.val) :
    Continuous (fun x => action c u v x b) := by
  have hb' : b.val ∈ Set.Ioc (0:ℝ) 1 := ⟨hb,b.property.2⟩
  have ha : (1:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by simp
  have he : ∀ z : ℂ, ‖z‖ ≤ 1 →
      AnalyticAt ℂ (fun p => response c u v ((↑(1:ℝ):ℂ)*(1-p)) b.val) z := by
    intro z hz
    apply response_at (A := fun z => (↑(1:ℝ):ℂ)*(1-z)) (B := fun _ => b.val)
    intro i j
    exact kernel_at (A := fun z => (↑(1:ℝ):ℂ)*(1-z)) (B := fun _ => b.val)
      (dc_ne ha hb' (hu i) (hu j) hz) (dc_ne ha hb' (hv i) (hv j) hz)
      (dn_left ha hb' (hu i) (hu j) hz) (dn_left ha hb' (hv i) (hv j) hz)
      (by fun_prop) analyticAt_const
  simpa only [action,ofReal_one,one_mul,sub_sub_cancel] using slice_cont he

theorem right_cont (c : ι → ℝ) (hu : InRange u) (hv : InRange v) (ha : 0 < a.val) :
    Continuous (action c u v a) := by
  have ha' : a.val ∈ Set.Ioc (0:ℝ) 1 := ⟨ha,a.property.2⟩
  have hb : (1:ℝ) ∈ Set.Ioc (0:ℝ) 1 := by simp
  have he : ∀ z : ℂ, ‖z‖ ≤ 1 →
      AnalyticAt ℂ (fun p => response c u v a.val ((↑(1:ℝ):ℂ)*(1-p))) z := by
    intro z hz
    apply response_at (A := fun _ => a.val) (B := fun z => (↑(1:ℝ):ℂ)*(1-z))
    intro i j
    apply kernel_at (A := fun _ => a.val) (B := fun z => (↑(1:ℝ):ℂ)*(1-z))
    · rw [dc_swap]; exact dc_ne hb ha' (hu j) (hu i) hz
    · rw [dc_swap]; exact dc_ne hb ha' (hv j) (hv i) hz
    · exact dn_right ha' hb (hu i) (hu j) hz
    · exact dn_right ha' hb (hv i) (hv j) hz
    · exact analyticAt_const
    · fun_prop
  simpa only [action,ofReal_one,one_mul,sub_sub_cancel] using! slice_cont he
end Response.SAT.Disk
