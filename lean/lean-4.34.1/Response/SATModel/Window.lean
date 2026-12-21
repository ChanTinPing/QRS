module

public import Response.SATModel.Transport
@[expose] public section

/-!
# A shared inverse budget for the derivative and the original test

Both a whole field and a field with one added mark pay the inverse
survival of the first arm. In particular one can take a polynomial
limit after differentiation, without treating the two signs as iid
once a mark has been distinguished.
-/
noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real Filter
open ER (Law UnitInterval)
open SAT (Input independent)
open SATSign (invValue invValue_meas invValue_nonneg)
open scoped Topology

def tax (u : Input) := invValue u.1

theorem tax_meas : Measurable tax := invValue_meas.comp measurable_fst

structure Budget (μ : Measure Input) (C : ℝ) : Prop where
  alive : ∀ᵐ u ∂μ, Pos u
  integ : Integrable tax μ
  cost : (∫ u,tax u ∂μ) ≤ C

variable {μ : Measure Input} [IsFiniteMeasure μ] {P Q M : Law} {t d C : ℝ}

theorem path_budget (hp : Alive P) (hq : Alive Q) (hd : 0 ≤ d)
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    Budget (path d P Q t) (reserve d P Q) := by
  have hh := (hp.blend_on hq ht).compound hd
  let A := arm d (blend P Q t)
  refine ⟨?_,?_,?_⟩
  · unfold path fullField independent
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hh.1,
      Measure.quasiMeasurePreserving_snd.ae hh.1] with u ha hb
    exact ⟨ha,hb⟩
  · change Integrable (fun z : Input => invValue z.1) (A.toMeasure.prod A.toMeasure)
    simpa only [mul_one,A] using hh.2.mul_prod (integrable_const (1:ℝ) (μ := A.toMeasure))
  · have h := integral_prod_mul (μ := A.toMeasure) (ν := A.toMeasure)
      invValue (fun _ => (1:ℝ))
    simp only [mul_one,integral_const,probReal_univ,one_smul] at h
    exact h.trans_le (reserve_bound hp hq hd ht)

theorem pos_set : MeasurableSet {u : Input | Pos u} := by
  have h₁ : Measurable (fun u : Input => u.1.val) := measurable_subtypeVal.comp measurable_fst
  have h₂ : Measurable (fun u : Input => u.2.val) := measurable_subtypeVal.comp measurable_snd
  have h₀ : Measurable (fun _ : Input => (0 : ℝ)) := measurable_const
  exact (measurableSet_lt h₀ h₁).inter (measurableSet_lt h₀ h₂)

theorem Budget.mark (h : Budget μ C) (hp : Alive P) :
    Budget (marked P μ) ((reciprocal P + 1) * C) := by
  let ν := P.toMeasure.prod μ
  have hv : ∀ᵐ u ∂ν, 0 < u.1.val ∧ Pos u.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hp.1).and
      (Measure.quasiMeasurePreserving_snd.ae h.alive)
  have hl : (fun u : UnitInterval × Input => tax (left u.1 u.2)) =
      fun u => invValue u.1 * tax u.2 := by
    funext u
    exact mul_inv _ _
  have hr : (fun u : UnitInterval × Input => tax (right u.1 u.2)) =
      fun u => (1:ℝ) * tax u.2 := by
    funext u; rw [one_mul]; rfl
  have hi : Integrable tax (marked P μ) := by
    rw [marked,integrable_add_measure,
      integrable_map_measure tax_meas.aestronglyMeasurable left_meas.aemeasurable,
      integrable_map_measure tax_meas.aestronglyMeasurable right_meas.aemeasurable]
    change Integrable (fun u => tax (left u.1 u.2)) ν ∧
      Integrable (fun u => tax (right u.1 u.2)) ν
    rw [hl,hr]
    exact ⟨hp.2.mul_prod h.integ,(integrable_const _).mul_prod h.integ⟩
  refine ⟨?_,hi,?_⟩
  · rw [marked,ae_add_measure_iff,ae_map_iff left_meas.aemeasurable pos_set,
      ae_map_iff right_meas.aemeasurable pos_set]
    constructor
    · filter_upwards [hv] with u hu
      exact ⟨mul_pos hu.1 hu.2.1,hu.2.2⟩
    · filter_upwards [hv] with u hu
      exact ⟨hu.2.1,mul_pos hu.1 hu.2.2⟩
  · rw [mark_formula P tax_meas hi,hl,hr,
      integral_prod_mul invValue tax,integral_prod_mul (fun _ => (1:ℝ)) tax,
      integral_const,probReal_univ,one_smul,← add_mul]
    exact mul_le_mul_of_nonneg_left h.cost (add_nonneg (reciprocal_nonneg _) zero_le_one)

theorem Budget.error (h : Budget μ C) {f g : Input → ℝ} (hf : Measurable f)
    (hg : Continuous g) {r : ℝ} (hr : 0 ≤ r) (he : ∀ u, Pos u → |f u - g u| ≤ r * tax u) :
    Integrable f μ ∧ |(∫ u,f u ∂μ) - ∫ u,g u ∂μ| ≤ r * C := by
  have hu : ∀ᵐ u ∂μ, ‖f u - g u‖ ≤ r * tax u := by
    filter_upwards [h.alive] with u hu
    rw [Real.norm_eq_abs]
    exact he u hu
  have hi : Integrable (fun u => f u - g u) μ :=
    (h.integ.const_mul r).mono' (hf.sub hg.measurable).aestronglyMeasurable hu
  have hi' : Integrable f μ := by
    have h0 : Integrable (fun u => (f u - g u) + g u) μ := hi.add (SAT.compact_int hg)
    simpa only [sub_add_cancel] using h0
  refine ⟨hi',?_⟩
  rw [← integral_sub hi' (SAT.compact_int hg),← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le (h.integ.const_mul r) hu).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.cost hr

def Approx (f : Input → ℝ) : Prop :=
  Measurable f ∧ ∃ (g : ℕ → Input → ℝ) (r : ℕ → ℝ),
    Tendsto r atTop (𝓝 0) ∧ (∀ n, 0 ≤ r n) ∧ (∀ n, Term (g n)) ∧
    ∀ n u, Pos u → |f u - g n u| ≤ r n * tax u

theorem Approx.integ {f : Input → ℝ} (hf : Approx f) (h : Budget μ C) :
    Integrable f μ := by
  obtain ⟨hm,g,r,_,hr,hg,he⟩ := hf
  exact (h.error hm (hg 0).continuous (hr 0) (he 0)).1

theorem Approx.segment {f : Input → ℝ} (hf : Approx f)
    (hp : Alive P) (hq : Alive Q) (hd : 0 ≤ d) : Segment d P Q f := by
  obtain ⟨hm,g,r,h0,hr,hg,he⟩ := hf
  have ht (n : ℕ) := (hg n).segment hd P Q
  let B := reserve d P Q
  let L := d * (((reciprocal Q + 1) * B) + ((reciprocal P + 1) * B))
  have ha : TendstoUniformlyOn (fun n => price d P Q (g n)) (price d P Q f)
      atTop (Set.Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hb : Tendsto (fun n => r n * B) atTop (𝓝 0) := by simpa using h0.mul_const B
    filter_upwards [hb.eventually (gt_mem_nhds hε)] with n hn
    intro x hx
    rw [Real.dist_eq]
    exact ((path_budget hp hq hd hx).error hm (hg n).continuous (hr n) (he n)).2.trans_lt hn
  have hb : TendstoUniformlyOn (fun n => variation d P Q (g n)) (variation d P Q f)
      atTop (Set.Ioo 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hl : Tendsto (fun n => r n * L) atTop (𝓝 0) := by simpa using h0.mul_const L
    filter_upwards [hl.eventually (gt_mem_nhds hε)] with n hn
    intro x hx
    have h := path_budget hp hq hd (Set.Ioo_subset_Icc_self hx)
    have h1 := ((h.mark hq).error hm (hg n).continuous (hr n) (he n)).2
    have h2 := ((h.mark hp).error hm (hg n).continuous (hr n) (he n)).2
    apply lt_of_le_of_lt _ hn
    rw [Real.dist_eq,variation,variation,← mul_sub,abs_mul,abs_of_nonneg hd,
      sub_sub_sub_comm]
    exact le_trans (mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add h1 h2)) hd) (le_of_eq (by unfold L B; ring))
  refine ⟨ha.continuousOn (Eventually.frequently (Eventually.of_forall (fun n => (ht n).1))),?_⟩
  exact fun x hx => hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hb
    (Eventually.of_forall (fun n => (ht n).2))
    (fun u hu => ha.tendsto_at (Set.Ioo_subset_Icc_self hu)) hx

#print axioms Approx.segment
end Response.SATModel.Field
