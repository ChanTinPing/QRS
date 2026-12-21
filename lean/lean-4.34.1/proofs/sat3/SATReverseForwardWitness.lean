module

public import SATReverseVisiblePrice
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory BoundedContinuousFunction
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.ER Filter Set
namespace Response.SATModel.ReverseReport

variable {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
variable {X : A → ℝ} {Y : ℕ → A → ℝ}

variable {I : ℕ → Type*} [∀ n,MeasurableSpace (I n)] [∀ n,MeasurableSingletonClass (I n)]
  [∀ n,Countable (I n)]

theorem error_buffer {ε : ℝ} (hε : 0<ε) (M : ℝ) :
    ∃ δ : ℝ≥0∞,0<δ ∧ ENNReal.ofReal M * δ ≤ ENNReal.ofReal ε := by
  have hp : 0 < 1+|M| := by positivity
  refine ⟨ENNReal.ofReal (ε/(1+|M|)),ENNReal.ofReal_pos.mpr (by positivity),?_⟩
  have h : M ≤ 1+|M| := by linarith [le_abs_self M]
  refine (mul_le_mul_left (ENNReal.ofReal_le_ofReal h) _).trans ?_
  rw [← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne']

theorem witness_shift (L : ∀ n,A → I n) (a : ∀ n,I n → ℝ)
    (hL : ∀ n,Measurable (L n)) (hX : Measurable X)
    (hx : ∀ x,X x ∈ Icc 0 1) (ha : ∀ n i,a n i ∈ Icc 0 1)
    (h : Tendsto (fun n=>∫ x,|X x-a n (L n x)| ∂μ) atTop (𝓝 0))
    {W : ℝ → ℝ} (hw : Measurable W) (hi : Integrable (fun x=>W (X x)) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞,0<δ ∧ ∀ᶠ n in atTop,
      ∀ (D B : I n → ℝ≥0∞) (f : A → ℝ≥0∞), Measurable f →
      (∀ i,D i ≤ 2) → (∀ x,f x ≤ 2) → (∫⁻ x,B (L n x) ∂μ) ≤ δ →
      (∀ i,D i ≤ (∫⁻ y,f y ∂ProbabilityTheory.cond μ (L n ⁻¹' {i})) + B i) →
      (∫⁻ x, ENNReal.ofReal (W (X x)) * D (L n x) ∂μ) ≤
        (∫⁻ x, ENNReal.ofReal (W (X x)) * f x ∂μ) + ENNReal.ofReal ε := by
  have hy (n : ℕ) : Measurable (fun x=>a n (L n x)) :=
    (measurable_of_countable (a n)).comp (hL n)
  have h5 : 0 < ε/5 := by positivity
  obtain ⟨g,hg⟩ := test_price μ hX hy hx (fun n x=>ha n (L n x)) h hw hi h5
  obtain ⟨δ,hδ,hM⟩ := error_buffer h5 ‖g‖
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hg] with n hn D B f hf hD hF hB hco
  let w := fun i=> ENNReal.ofReal (g (a n i))
  have hb (i : I n) : w i ≤ ENNReal.ofReal ‖g‖ := by
    apply ENNReal.ofReal_le_ofReal
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (g.norm_coe_le_norm _))
  have hv : Measurable (fun x=>W (X x)) := hw.comp hX
  have hm : Measurable (fun x=>g (a n (L n x))) := g.continuous.measurable.comp (hy n)
  have hr := coarse_shift μ (hL n) hb D B hf hco
  have hr' : (∫⁻ x, ENNReal.ofReal |g (a n (L n x))-W (X x)| ∂μ) ≤ ENNReal.ofReal (ε/5) := by
    simp_rw [abs_sub_comm (g _) (W _)]
    exact hn
  have hc := forward_compare μ hF hm hv hr'
  refine (forward_compare μ (D:=fun x=>D (L n x)) (fun x=>hD _) hv hm hn).trans ?_
  refine (add_le_add (hr.trans (add_le_add hc
    ((mul_le_mul_right hB _).trans hM))) le_rfl).trans_eq ?_
  have hsum : 2*ENNReal.ofReal (ε/5) + ENNReal.ofReal (ε/5) + 2*ENNReal.ofReal (ε/5) =
      ENNReal.ofReal ε := by
    rw [←show ENNReal.ofReal 2 = 2 by norm_num, ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),
      ←ENNReal.ofReal_add (by positivity) h5.le,
      ←ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  simp only [add_assoc] at hsum ⊢
  rw [hsum]

#print axioms witness_shift
end Response.SATModel.ReverseReport
