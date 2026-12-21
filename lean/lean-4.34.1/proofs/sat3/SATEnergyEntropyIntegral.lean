module

public import SATEnergyEntropyHomogeneous
@[expose] public section

/-! Integrated modulus, uniform over arbitrary dominating measures, including
continuous report alphabets. The mixing weights may vanish. -/
noncomputable section
open scoped Classical Topology
open Finset MeasureTheory Response.SATGraph Filter
namespace Response.SATModel.ReverseReport.Cavity
variable {I X : Type} [Fintype I] [MeasurableSpace X] {μ : Measure X}

structure Rows (μ : Measure X) (x : X → I → ℝ) : Prop where
  nn : ∀ᵐ a ∂μ, ∀ i, 0 ≤ x a i
  int : ∀ i, Integrable (fun a => x a i) μ

def H (μ : Measure X) (x : X → I → ℝ) := ∫ a, hrow (x a) ∂μ
def mass (μ : Measure X) (x : X → I → ℝ) := ∫ a, ∑ i, x a i ∂μ
def variation (μ : Measure X) (x y : X → I → ℝ) :=
  ∑ i, ∫ a, |x a i - y a i| ∂μ

variable {x y : X → I → ℝ}

theorem Rows.total (hx : Rows μ x) : Integrable (fun a => ∑ i, x a i) μ :=
  integrable_finsetSum _ fun i _ => hx.int i

theorem Rows.cost (hx : Rows μ x) : Integrable (fun a => hrow (x a)) μ := by
  obtain ⟨C,_,h⟩ := hrow_tv I 1 zero_lt_one
  have hm : AEMeasurable x μ := aemeasurable_pi_iff.mpr fun i => (hx.int i).aemeasurable
  refine (hx.total.add (hx.total.const_mul C)).mono'
    ((hrow_cont.measurable.comp_aemeasurable hm).aestronglyMeasurable) ?_
  filter_upwards [hx.nn] with a ha
  have hb := h (x a) 0 ha (fun _ => le_rfl)
  have he : hrow (0 : I → ℝ) = 0 := by simp [hrow,cash]
  rw [Real.norm_eq_abs]
  simpa [he, fun i => abs_of_nonneg (ha i)] using hb

theorem entropy_bound (ε C : ℝ)
    (h : ∀ x y : I → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ y i) →
      |hrow x - hrow y| ≤ ε * ((∑ i,x i)+(∑ i,y i)) + C * ∑ i, |x i - y i|)
    (hx : Rows μ x) (hy : Rows μ y) :
    |H μ x - H μ y| ≤ ε * (mass μ x + mass μ y) + C * variation μ x y := by
  have hw (i : I) : Integrable (fun z => |x z i - y z i|) μ :=
    ((hx.int i).sub (hy.int i)).abs
  have hu : Integrable (fun z => ∑ i, |x z i - y z i|) μ := integrable_finsetSum _ fun i _=>hw i
  have hk : Integrable (fun a => (∑ i, x a i) + (∑ i,y a i)) μ := hx.total.add hy.total
  unfold H mass variation
  rw [←integral_sub hx.cost hy.cost,← Real.norm_eq_abs,
    ←integral_add hx.total hy.total,←integral_const_mul,
    ←integral_finsetSum _ (fun i _ => hw i),←integral_const_mul,
    ←integral_add (hk.const_mul ε) (hu.const_mul C)]
  apply norm_integral_le_of_norm_le
    ((hk.const_mul ε).add (hu.const_mul C))
  filter_upwards [hx.nn,hy.nn] with a ha hb
  exact (Real.norm_eq_abs _).trans_le (h _ _ ha hb)

theorem entropy_limit {u : ℕ → X → I → ℝ} (hu : ∀ n, Rows μ (u n)) (hx : Rows μ x)
    (hm : ∀ n, mass μ (u n) = 1) (hn : mass μ x = 1)
    (h : ∀ i, Tendsto (fun n => ∫ a, |u n a i - x a i| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => H μ (u n)) atTop (𝓝 (H μ x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C,_,hc⟩ := hrow_tv I (ε/4) (by positivity)
  have hv : Tendsto (fun n => variation μ (u n) x) atTop (𝓝 0) := by
    simpa [variation] using tendsto_finsetSum (s:=univ) (fun i _ => h i)
  have he := hv.const_mul C
  rw [mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds (show 0 < ε/2 from half_pos hε))] with n hn'
  have hc' := entropy_bound _ _ hc (hu n) hx
  rw [hm n,hn] at hc'
  rw [Real.dist_eq]
  linarith

#print axioms entropy_limit
end Response.SATModel.ReverseReport.Cavity
