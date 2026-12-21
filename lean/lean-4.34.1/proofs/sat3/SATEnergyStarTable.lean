module

public import SATEnergyStarContract
@[expose] public section
noncomputable section
open scoped Classical Topology ENNReal ProbabilityTheory
open Finset MeasureTheory ProbabilityTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal ER WindowTrace.FixedBank.Palm
set_option maxHeartbeats 650000

variable {m n d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}


variable {I X : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem representatives (q : X → I) (a : I → ℝ) (ha : ∀ i,μ.real (q ⁻¹' {i}) = a i)
    (P : X → Prop) (h : ∀ᵐ x ∂μ,P x) :
    ∃ r : I → X, (∀ x,q (r (q x)) = q x) ∧ (∀ i,a i ≠ 0 → P (r i) ∧ q (r i) = i) := by
  have aux (i : I) : ∃ y, (∀ x, q x = i → q y = i) ∧ (a i ≠ 0 → P y ∧ q y = i) := by
    by_cases hn : a i ≠ 0
    · have hyes : ∃ y, P y ∧ q y = i := by
        by_contra hno
        apply hn
        rw [←ha,measureReal_def, measure_mono_null _ (ae_iff.mp h), ENNReal.toReal_zero]
        exact fun y hy hp => hno ⟨y,hp,hy⟩
      obtain ⟨y,hp,hq⟩ := hyes
      exact ⟨y,fun _ _ => hq,fun _ => ⟨hp,hq⟩⟩
    · by_cases hy : ∃ y,q y = i
      · obtain ⟨y,hq⟩ := hy
        exact ⟨y,fun _ _ => hq,fun hh => (hn hh).elim⟩
      · obtain ⟨y,_⟩ := h.exists
        exact ⟨y,fun x he => (hy ⟨x,he⟩).elim,fun hh => (hn hh).elim⟩
  choose r hr ht using aux
  exact ⟨r,fun x => hr _ x rfl,ht⟩

theorem tabulate_row (q : X → I) (hq : Measurable q) (a : I → ℝ)
    (ha : ∀ i,μ.real (q ⁻¹' {i}) = a i) (r : I → X) (hr : ∀ x,q (r (q x)) = q x)
    (f : X → ℝ) (hf : ∀ x y,q x = q y → f x = f y) :
    (∫ x,f x ∂μ) = ∑ i,a i * f (r i) := by
  let g := f ∘ r
  have hfg : f = fun x => g (q x) := funext fun x => hf x _ (hr x).symm
  have hm := measurable_of_countable g
  conv_lhs =>
    rw [hfg, ← integral_map hq.aemeasurable hm.aestronglyMeasurable]
  have h₁ : Integrable g (μ.map q) := by
    refine (integrable_const (∑ i, ‖g i‖)).mono' hm.aestronglyMeasurable ?_
    exact ae_of_all _ fun i => single_le_sum (f:=fun j => ‖g j‖)
      (fun _ _ => norm_nonneg _) (mem_univ i)
  rw [integral_fintype h₁]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul,←ha,measureReal_def,Measure.map_apply hq (measurableSet_singleton _)]
  rfl

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem fresh_positive (hf : FreshTags) (s : Bool) (t : PublicType)
    (W : I → words d t) (ℓ : Fin t.1 → Tag d (!s)) (a : I → ℝ)
    (ha : ∑ i,a i = 1)
    (hw : ∀ i,a i ≠ 0 → raw d s t (W i) ≠ 0)
    (ht : ∀ i,a i ≠ 0 → tags (!s) (W i) = ℓ) :
    0 < (typeRate d s t * ∏ i,tagMass (d:=d) (!s) (ℓ i)).toReal := by
  obtain ⟨i,hi⟩ : ∃ i,a i ≠ 0 := by
    by_contra! hz
    simp [hz] at ha
  have hne := hw i hi
  have htag : (fun k => tag (!s) (W i k)) = ℓ := ht i hi
  rw [←hf]
  refine ENNReal.toReal_pos ?_ ?_
  · intro he
    have h₁ := (_root_.tsum_eq_zero_iff (α := ENNReal)).mp he (W i)
    simp only [htag,↓reduceIte] at h₁
    exact hne (by simp [raw,h₁])
  · exact ne_top_of_le_ne_top (native_type_lt d s t)
      ((_root_.tsum_le_tsum (α := ENNReal)) fun w => by split <;> simp)

#print axioms tabulate_row
#print axioms fresh_positive
end Response.SATModel.ReverseReport.Cavity
