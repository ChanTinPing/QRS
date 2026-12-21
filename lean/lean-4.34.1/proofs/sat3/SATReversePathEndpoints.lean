module

public import SATReverseHellingerLimit
public import SATReverseHellingerExtremes
public import Mathlib.Analysis.SpecificLimits.Basic
@[expose] public section

/-! A finite path law converts compact interior angular bounds to any
two field inputs, including random inputs and endpoint atoms. -/
noncomputable section
open scoped Topology
open Set MeasureTheory Filter Real
namespace Response.SATModel.ReverseReport

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem pathHellinger_nearEndpoints {F : Ω → ℝ → ℝ} {M : ℝ}
    (hF : Measurable (fun p : Ω × ℝ => F p.1 p.2))
    (hMap : ∀ᵐ z ∂μ,ContinuousOn (F z) (Icc 0 1) ∧ MapsTo (F z) (Icc 0 1) (Icc 0 1))
    (hBound : ∀ a b : ℝ,0<a → a<b → b<π/2 →
      (∫ z,bernRootSq (F z (angleField a)) (F z (angleField b)) ∂μ)≤M) :
    (∫ z,bernRootSq (F z 0) (F z 1) ∂μ)≤M := by
  let a := fun n : ℕ => (π/2)/(3*((n:ℝ)+1))
  let b := fun n : ℕ => π/2-a n
  let X := fun n z => F z (angleField (a n))
  let Y := fun n z => F z (angleField (b n))
  have ha (n : ℕ) : 0<a n := div_pos Real.pi_div_two_pos (by positivity)
  have ha' (n : ℕ) : a n≤π/6 := by
    have hD : (3:ℝ)≤3*((n:ℝ)+1) := by linarith only [show (0:ℝ)≤n from Nat.cast_nonneg n]
    change (π/2)/(3*((n:ℝ)+1))≤π/6
    calc
      _ ≤ (π/2)/3 := div_le_div_of_nonneg_left Real.pi_div_two_pos.le (by norm_num) hD
      _ = _ := by ring
  have hlt (n : ℕ) : a n<b n := by
    change a n<π/2-a n
    linarith only [ha' n,Real.pi_pos]
  have hb (n : ℕ) : b n<π/2 := sub_lt_self _ (ha n)
  have hangle : Continuous angleField := by unfold angleField; fun_prop
  have ha0 : Tendsto a atTop (𝓝 0) := by
    have hz := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
    have hw := hz.const_mul (π/6)
    convert hw using 1
    · funext n
      dsimp only [a]
      rw [div_eq_mul_inv,one_div,mul_inv_rev]
      ring
    · simp
  have hb1 : Tendsto b atTop (𝓝 (π/2)) := by
    simpa only [b,sub_zero] using
      (show Tendsto (fun _ : ℕ => π/2) atTop (𝓝 (π/2)) from tendsto_const_nhds).sub ha0
  have hXa : Tendsto (angleField ∘ a) atTop (𝓝 0) := by
    simpa [angleField] using (hangle.tendsto 0).comp ha0
  have hYb : Tendsto (angleField ∘ b) atTop (𝓝 1) := by
    simpa [angleField] using (hangle.tendsto (π/2)).comp hb1
  have hIn (t : ℝ) : angleField t∈Icc 0 1 :=
    ⟨sq_nonneg _,by dsimp only [angleField]; nlinarith only [Real.sin_sq_add_cos_sq t,sq_nonneg (Real.cos t)]⟩
  change _ ≤ M
  refine bernRootSq_endpoint_le (X:=X) (Y:=Y) ?_ ?_ ?_ ?_ ?_
  · exact fun n => hF.comp (measurable_id.prodMk measurable_const)
  · exact fun n => hF.comp (measurable_id.prodMk measurable_const)
  · intro n
    filter_upwards [hMap] with z hz
    exact ⟨hz.2 (hIn _),hz.2 (hIn _)⟩
  · filter_upwards [hMap] with z hz
    have hXmem : ∀ᶠ n in (atTop : Filter ℕ), (angleField ∘ a) n∈Icc (0:ℝ) 1 :=
      Eventually.of_forall (fun n => hIn (a n))
    have hYmem : ∀ᶠ n in (atTop : Filter ℕ), (angleField ∘ b) n∈Icc (0:ℝ) 1 :=
      Eventually.of_forall (fun n => hIn (b n))
    exact ⟨(hz.1 0 ⟨le_rfl,zero_le_one⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hXa,hXmem⟩),
      (hz.1 1 ⟨zero_le_one,le_rfl⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hYb,hYmem⟩)⟩
  · exact fun n => hBound _ _ (ha n) (hlt n) (hb n)

theorem pathHellinger_randomEndpoints {F : Ω → ℝ → ℝ} {x y : Ω → ℝ} {M : ℝ}
    (hF : Measurable (fun p : Ω × ℝ => F p.1 p.2))
    (hx : Measurable x) (hy : Measurable y)
    (hFields : ∀ᵐ z ∂μ,x z∈Icc 0 1 ∧ y z∈Icc 0 1)
    (hPath : ∀ᵐ z ∂μ,MapsTo (F z) (Icc 0 1) (Icc 0 1) ∧
      (MonotoneOn (F z) (Icc 0 1) ∨ AntitoneOn (F z) (Icc 0 1)))
    (hEnd : (∫ z,bernRootSq (F z 0) (F z 1) ∂μ)≤M) :
    (∫ z,bernRootSq (F z (x z)) (F z (y z)) ∂μ)≤M := by
  let I := fun z => bernRootSq (F z (x z)) (F z (y z))
  let J := fun z => bernRootSq (F z 0) (F z 1)
  have hm (g : Ω → ℝ) (hg : Measurable g) : Measurable (fun z => F z (g z)) :=
    hF.comp (measurable_id.prodMk hg)
  have hI : AEStronglyMeasurable I μ := by
    have hx' := hm x hx
    have hy' := hm y hy
    exact (show Measurable I by unfold I bernRootSq; fun_prop).aestronglyMeasurable
  have hJ : AEStronglyMeasurable J μ := by
    have hx' := hm (fun _ => 0) measurable_const
    have hy' := hm (fun _ => 1) measurable_const
    exact (show Measurable J by unfold J bernRootSq; fun_prop).aestronglyMeasurable
  have hJi := (integrable_const (2:ℝ)).mono' hJ (by
    filter_upwards [hPath] with z hz
    have h := bernRootSq_bounded (hz.1 ⟨le_rfl,zero_le_one⟩) (hz.1 ⟨zero_le_one,le_rfl⟩)
    rw [Real.norm_of_nonneg (show 0≤J z from h.1)]
    exact h.2)
  have hle : ∀ᵐ z ∂μ,I z≤J z := by
    filter_upwards [hPath,hFields] with z hz hf
    rcases hz.2 with hm|hm
    · exact bernRootSq_from_monotone hm hf.1 hf.2
    · exact bernRootSq_from_antitone hm hf.1 hf.2
  have hIi := hJi.mono' hI (by
    filter_upwards [hle] with z hz
    have h0 : 0≤I z := add_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [Real.norm_of_nonneg h0]
    exact hz)
  exact (integral_mono_ae hIi hJi hle).trans hEnd

#print axioms pathHellinger_nearEndpoints
#print axioms pathHellinger_randomEndpoints
end Response.SATModel.ReverseReport

