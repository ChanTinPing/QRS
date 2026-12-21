module

public import SATEnergyEntropyPair
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.FactorsThrough
@[expose] public section

/-! A bounded logarithmic forecast on a coarse label. We add ε to
each of the four letters, spending at most 4ε on the mass side.
Thus we do not need uniform integrability of logarithms on null fibres. -/
noncomputable section
open scoped Classical Topology ENNReal MeasureTheory
open Finset MeasureTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
variable {I X T : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [mX : MeasurableSpace X] [MeasurableSpace T] [Countable T] [MeasurableSingletonClass T]
  (μ : Measure X) [IsProbabilityMeasure μ] (r : X → T) (c : X → I)

def event (i : I) (x : X) : ℝ := if c x = i then 1 else 0

structure Forecast (T I : Type) [Fintype I] where
  p : T → I → ℝ
  nn : ∀ t i,0 ≤ p t i
  top : ∀ t, ∑ i,p t i ≤ 1

variable {μ r c}
namespace Forecast

omit [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace T]
    [Countable T] [MeasurableSingletonClass T] in
theorem range (b : Forecast T I) (t : T) (i : I) : b.p t i ≤ 1 :=
  (single_le_sum (fun i _ => b.nn t i) (mem_univ i)).trans (b.top t)

omit [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace T]
    [Countable T] [MeasurableSingletonClass T] in
theorem bound (b : Forecast T I) {ε : ℝ} (he : 0 < ε) (t : T) (i : I) :
    ‖-log (b.p t i + ε)‖ ≤ |log ε| + |log (1+ε)| := by
  rw [norm_neg,Real.norm_eq_abs]
  have hl := Real.log_le_log he (le_add_of_nonneg_left (b.nn t i))
  have hu := Real.log_le_log (he.trans_le (le_add_of_nonneg_left (b.nn t i)))
    (add_le_add_left (b.range t i) ε)
  exact abs_le.mpr ⟨by linarith [neg_le_abs (log ε),abs_nonneg (log (1+ε))],
    by linarith [le_abs_self (log (1+ε)),abs_nonneg (log ε)]⟩

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem int (b : Forecast T I) (hr : Measurable r) {ε : ℝ} (he : 0 < ε) (i : I) :
    Integrable (fun x => -log (b.p (r x) i + ε)) μ := by
  exact (integrable_const _).mono'
    (((measurable_of_countable (fun t => -log (b.p t i + ε))).comp hr).aestronglyMeasurable)
    (ae_of_all _ (fun x => b.bound he (r x) i))

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] in
private theorem together {A : Type} [MeasurableSpace A] {v : A → I → ℝ}
    (h : ∀ i, Measurable (fun x => v x i)) : Measurable v := Measurable.of_eval h

theorem recover (μ : Measure X) [IsProbabilityMeasure μ]
    (hr : Measurable r) (hc : Measurable c) :
    ∃ b : Forecast T I, ∀ ε : ℝ, 0 < ε →
      (∫ x,-log (b.p (r x) (c x)+ε) ∂μ) ≤ H μ (Prediction.predict μ (event c)
        (MeasurableSpace.comap r inferInstance)) := by
  let m := MeasurableSpace.comap r inferInstance
  let _ : MeasurableSpace X := mX
  have hm : m ≤ mX := hr.comap_le
  have hI (i : I) : Integrable (event c i) μ := by
    have he : event c i = (c ⁻¹' {i}).indicator (fun _ => (1:ℝ)) := by
      funext x; simp [event,Set.indicator]
    rw [he]
    exact (integrable_const _).indicator (hc (measurableSet_singleton i))
  let p := Prediction.predict μ (event c) m
  have hp : Rows μ p := Prediction.rows fun i => ae_of_all _ fun x => by
    change 0 ≤ event c i x
    unfold event; split <;> norm_num
  have hone : ∀ᵐ x ∂μ,∑ i,p x i = 1 := by
    have hs := condExp_finsetSum (s:=univ) (f:=event c) (fun i _ => hI i) m
    have he : (∑ i,event c i) = fun _ => (1:ℝ) := by
      funext x
      simp [Finset.sum_apply,event]
    rw [he,condExp_const hm] at hs
    filter_upwards [hs] with x hx
    rw [Finset.sum_apply] at hx
    exact hx.symm
  have hm' : Measurable[m] p := by
    exact @together I X m p fun i => (stronglyMeasurable_condExp (μ:=μ) (m:=m) (f:=event c i)).measurable
  obtain ⟨a,_,ha⟩ := hm'.exists_eq_measurable_comp
  let b : Forecast T I :=
    { p := fun t => if (∀ i,0 ≤ a t i) ∧ (∑ i,a t i) = 1 then a t else 0
      nn := fun t i => by split <;> first | exact le_rfl | exact ‹(∀ i,0 ≤ a t i) ∧ (∑ i,a t i) = 1›.1 i
      top := fun t => by split <;> first | exact ‹(∀ i,0 ≤ a t i) ∧ (∑ i,a t i) = 1›.2.le | simp }
  have hb : ∀ᵐ x ∂μ,b.p (r x) = p x := by
    filter_upwards [hp.nn,hone] with x hx hx'
    have h : a (r x) = p x := (congrFun ha x).symm
    simp only [b,h,ite_eq_left (And.intro hx hx')]
  refine ⟨b,fun ε he => ?_⟩
  let f (i : I) (x : X) := -log (b.p (r x) i + ε)
  have hf (i : I) : Integrable (f i * event c i) μ := by
    have hi : event c i = (c ⁻¹' {i}).indicator (fun _ => (1:ℝ)) := by
      funext x; simp [event,Set.indicator]
    rw [show f i * event c i = (c ⁻¹' {i}).indicator (f i) by
      funext x; simp [hi,Set.indicator]]
    exact (b.int (μ:=μ) hr he i).indicator (hc (measurableSet_singleton i))
  let g (i : I) := f i * μ[event c i | m]
  have hg (i : I) : μ[f i * event c i | m] =ᵐ[μ] g i :=
    condExp_mul_of_stronglyMeasurable_left
      (((measurable_of_countable (fun t => -log (b.p t i + ε))).comp
      (Measurable.of_comap_le (f:=r) le_rfl)).stronglyMeasurable) (hf i) (hI i)
  have hgi (i : I) : Integrable (g i) μ := integrable_condExp.congr (hg i)
  have heq : (fun x => -log (b.p (r x) (c x)+ε)) = fun x => ∑ i,(f i * event c i) x := by
    funext x; simp [event,f]
  rw [heq, integral_finsetSum _ fun i _ => hf i]
  refine le_trans (le_of_eq (b:=∫ x,∑ i,g i x ∂μ) ?_) ?_
  · rw [integral_finsetSum _ fun i _ => hgi i]
    refine sum_congr rfl fun i _ => ?_
    rw [←integral_condExp hm (f:=f i * event c i)]
    exact integral_congr_ae (hg i)
  apply integral_mono_ae (integrable_finsetSum _ fun i _ => hgi i) hp.cost
  filter_upwards [hp.nn,hone,hb] with x hx ho hbx
  change ∑ i,(-log (b.p (r x) i + ε)) * p x i ≤ hrow (p x)
  rw [hbx,hrow,ho,show cash 1 = 0 by simp [cash],zero_sub,←sum_neg_distrib]
  refine sum_le_sum fun i _ => ?_
  have hi := hx i
  rcases hi.eq_or_lt with hi|hi
  · simp [←hi,cash]
  rw [neg_mul,mul_comm]
  exact neg_le_neg (mul_le_mul_of_nonneg_left
    (log_le_log hi (le_add_of_nonneg_right he.le)) hi.le)

#print axioms recover
end Forecast
end Response.SATModel.ReverseReport.Cavity
