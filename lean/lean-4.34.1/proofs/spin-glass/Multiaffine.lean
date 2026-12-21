module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh
@[expose] public section

/-! # A nonvanishing bound for multiaffine polynomials

The inputs are independent real random variables, possibly with distinct
laws. Only singleton probabilities are required. For a nonzero coefficient
of the full product over a finite index set S, the probability of nonzero
evaluation is at least (1-p)^|S| when each atom has mass at most p.
-/

namespace Multiaffine
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
noncomputable section

variable {Ω I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {p : ℝ≥0∞}

def eval (S : Finset I) (c : Finset I → ℝ) (x : I → ℝ) : ℝ :=
  ∑ T ∈ S.powerset, c T * ∏ j ∈ T, x j

theorem eval_insert [DecidableEq I] {i : I} {S : Finset I} (hi : i ∉ S)
    (c : Finset I → ℝ) (x : I → ℝ) :
    eval (insert i S) c x = eval S c x + eval S (fun T => c (insert i T)) x * x i := by
  unfold eval
  rw [Finset.sum_powerset_insert hi, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.prod_insert (Finset.notMem_mono (Finset.mem_powerset.mp hT) hi)]
  ring

/-- The slope and intercept may be dependent on each other. Only the
last variable has to be independent of the pair. -/
theorem one_step {Y : Ω → ℝ × ℝ} {Z : Ω → ℝ} (hY : Measurable Y)
    (hZ : Measurable Z) (h : IndepFun Y Z P) (ha : ∀ t, P {ω | Z ω = t} ≤ p) :
    P {ω | (Y ω).2 ≠ 0} * (1-p) ≤ P {ω | (Y ω).1 + (Y ω).2 * Z ω ≠ 0} := by
  let B := {y : ℝ × ℝ | y.2 ≠ 0}
  let E := {z : (ℝ × ℝ) × ℝ | z.1.1 + z.1.2 * z.2 ≠ 0}
  have hB : MeasurableSet B := (measurableSet_eq_fun measurable_snd measurable_const).compl
  have hE : MeasurableSet E :=
    (measurableSet_eq_fun (by fun_prop : Measurable fun z : (ℝ × ℝ) × ℝ =>
      z.1.1 + z.1.2 * z.2) measurable_const).compl
  have hμ : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have he : P {ω | (Y ω).1 + (Y ω).2 * Z ω ≠ 0} = ((P.map Y).prod (P.map Z)) E := by
    rw [← h.map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable,
      Measure.map_apply (hY.prodMk hZ) hE]
    rfl
  have hb : P {ω | (Y ω).2 ≠ 0} = P.map Y B := (Measure.map_apply hY hB).symm
  rw [he, hb, Measure.prod_apply hE, mul_comm, ← lintegral_indicator_one hB,
    ← lintegral_const_mul _ (measurable_one.indicator hB)]
  refine lintegral_mono fun y => ?_
  by_cases hy : y ∈ B
  · rw [Set.indicator_of_mem hy, Pi.one_apply, mul_one]
    change y.2 ≠ 0 at hy
    let t := -y.1 / y.2
    have ha' : P.map Z {t} ≤ p := by
      rw [Measure.map_apply hZ (measurableSet_singleton _)]
      exact ha t
    refine (tsub_le_tsub_left ha' 1).trans ?_
    rw [← prob_compl_eq_one_sub (measurableSet_singleton _)]
    apply measure_mono
    intro z hz
    change y.1 + y.2 * z ≠ 0
    intro he'
    apply hz
    exact (eq_div_iff hy).mpr (by linarith)
  · rw [Set.indicator_of_notMem hy, mul_zero]
    exact bot_le

section
variable [DecidableEq I] {X : I → Ω → ℝ}

private def fill (S : Finset I) (x : S → ℝ) (j : I) :=
  if h : j ∈ S then x ⟨j,h⟩ else 0

private theorem eval_fill (S : Finset I) (c : Finset I → ℝ) (x : I → ℝ) :
    eval S c (fill S (fun j => x j)) = eval S c x := by
  refine Finset.sum_congr rfl fun T hT => congrArg (c T * ·) ?_
  refine Finset.prod_congr rfl fun j hj => ?_
  exact dite_eq_left ((Finset.mem_powerset.mp hT) hj)

private theorem fill_meas (S : Finset I) (c : Finset I → ℝ) :
    Measurable (fun x => eval S c (fill S x)) := by
  have h (j : I) : Measurable (fun x => fill S x j) := by
    by_cases hj : j ∈ S
    · simp only [fill, dite_eq_left hj]
      exact measurable_pi_apply _
    · simp only [fill, dite_eq_right hj]
      exact measurable_const
  unfold eval
  fun_prop

omit [IsProbabilityMeasure P] in
private theorem joint (h : iIndepFun X P) (hm : ∀ i, Measurable (X i))
    {i : I} {S : Finset I} (hi : i ∉ S) (c d : Finset I → ℝ) :
    let Y := fun ω => (eval S c (fun j => X j ω), eval S d (fun j => X j ω))
    Measurable Y ∧ IndepFun Y (X i) P := by
  let G := fun (z : S → ℝ) => (eval S c (fill S z), eval S d (fill S z))
  let W := fun ω (j : S) => X j ω
  have hG : Measurable G := (fill_meas S c).prodMk (fill_meas S d)
  have hW : Measurable W := Measurable.of_eval fun _ => hm _
  have h₀ := h.indepFun_finset S {i} (Finset.disjoint_singleton_right.mpr hi) hm
  have h₁ : IndepFun (G ∘ W) (X i) P :=
    h₀.comp hG (measurable_pi_apply (⟨i,Finset.mem_singleton_self i⟩ : ({i} : Finset I)))
  have he : G ∘ W = fun ω => (eval S c (fun j => X j ω), eval S d (fun j => X j ω)) := by
    funext ω
    exact Prod.ext (eval_fill S c (fun j => X j ω)) (eval_fill S d (fun j => X j ω))
  rw [he] at h₁
  exact ⟨he ▸ hG.comp hW,h₁⟩

end

/-- A multiaffine polynomial with nonzero full coefficient. The empty
product is included, and the index family may be infinite. -/
theorem nonzero {X : I → Ω → ℝ} (h : iIndepFun X P) (hm : ∀ i, Measurable (X i))
    {S : Finset I} {c : Finset I → ℝ} (hc : c S ≠ 0)
    (ha : ∀ i ∈ S, ∀ t, P {ω | X i ω = t} ≤ p) :
    (1-p)^S.card ≤ P {ω | eval S c (fun i => X i ω) ≠ 0} := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty => simp [eval, hc]
  | @insert i S hi ih =>
    let d := fun T => c (insert i T)
    have h' := ih (c := d) hc (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    obtain ⟨hY,hYZ⟩ := joint h hm hi c d
    rw [Finset.card_insert_of_notMem hi, pow_succ]
    refine (mul_le_mul_left h' _).trans ?_
    simp_rw [eval_insert hi]
    exact one_step hY (hm i) hYZ (ha i (Finset.mem_insert_self _ _))

omit [IsProbabilityMeasure P] in
theorem tanh_atom {Z : Ω → ℝ} {a : ℝ} (ha : a ≠ 0)
    (h : ∀ t, P {ω | Z ω = t} ≤ p) (t : ℝ) :
    P {ω | tanh (a * Z ω) = t} ≤ p := by
  refine (measure_mono ?_).trans (h (artanh t / a))
  intro ω hw
  change tanh (a * Z ω) = t at hw
  change Z ω = artanh t / a
  rw [← hw, artanh_tanh, mul_div_cancel_left₀ _ ha]

/-- The same bound after coordinatewise hyperbolic tangent transforms.
The nonzero multipliers may vary, for example with the edge distances. -/
theorem tanh_nonzero {X : I → Ω → ℝ} (h : iIndepFun X P) (hm : ∀ i, Measurable (X i))
    {S : Finset I} {c : Finset I → ℝ} (hc : c S ≠ 0)
    (ha : ∀ i ∈ S, ∀ t, P {ω | X i ω = t} ≤ p)
    {a : I → ℝ} (hne : ∀ i ∈ S, a i ≠ 0) :
    (1-p)^S.card ≤ P {ω | eval S c (fun i => tanh (a i * X i ω)) ≠ 0} := by
  let g := fun i (x : ℝ) => tanh (a i * x)
  have hg (i) : Measurable (g i) := by
    simp only [g, tanh_eq]
    fun_prop
  exact nonzero (h.comp g hg) (fun i => (hg i).comp (hm i)) hc
    (fun i hi => tanh_atom (hne i hi) (ha i hi))

end
end Multiaffine
