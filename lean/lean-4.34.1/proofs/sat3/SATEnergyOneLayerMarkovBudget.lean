module

public import SATEnergyCountableReadFiltration
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
@[expose] public section

/-! Replacing independent subtree continuation *probabilities* incurs
the sum of their errors, not their product or an independence claim for
the observed word. Conditioning both evaluations on the same actual
coarse report can only contract this error. -/
noncomputable section
open scoped Classical
open MeasureTheory Finset
namespace Response.SATModel.EnergyBridge

theorem unit_product_sub_le_abs_sum {I : Type*} (s : Finset I) (a b : I→ℝ)
    (ha : ∀ i, a i∈Set.Icc 0 1) (hb : ∀ i,b i∈Set.Icc 0 1) :
    |(∏ i∈s,a i)-(∏ i∈s,b i)| ≤ ∑ i∈s,|a i-b i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,sum_insert hi]
    have hA₀ : 0 ≤ ∏ j∈s,a j := Finset.prod_nonneg (fun j _=>(ha j).1)
    have hA₁ : ∏ j∈s,a j ≤ 1 := Finset.prod_le_one₀ (fun j _=>(ha j).1) (fun j _=>(ha j).2)
    calc
      _ = |(a i-b i)*(∏ j∈s,a j) + b i*((∏ j∈s,a j)-(∏ j∈s,b j))| := by congr 1; ring
      _ ≤ |a i-b i| * (∏ j∈s,a j) + b i*|(∏ j∈s,a j)-(∏ j∈s,b j)| := by
        simpa only [abs_mul,abs_of_nonneg hA₀,abs_of_nonneg (hb i).1] using abs_add_le ((a i-b i)*(∏ j∈s,a j)) (b i*((∏ j∈s,a j)-(∏ j∈s,b j)))
      _ ≤ |a i-b i| + ∑ j∈s,|a j-b j| := by
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hA₁)
          ((mul_le_of_le_one_left (abs_nonneg _) (hb i).2).trans ih)

theorem unit_weighted_product_sub_le_abs_sum {I : Type*} (s : Finset I) (a b : I→ℝ)
    (ha : ∀ i, a i∈Set.Icc 0 1) (hb : ∀ i,b i∈Set.Icc 0 1) {w : ℝ} (hw : w∈Set.Icc 0 1) :
    |w*(∏ i∈s,a i)-w*(∏ i∈s,b i)| ≤ ∑ i∈s,|a i-b i| := by
  rw [← mul_sub,abs_mul,abs_of_nonneg hw.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hw.2).trans (unit_product_sub_le_abs_sum s a b ha hb)

theorem condExp_oneLevel_abs_budget {Ω : Type*} [m₀ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (F G H : Ω→ℝ) (hf : Integrable F μ) (hg : Integrable G μ) (hh : Integrable H μ) :
    (∫ x,|μ[F | m] x-H x| ∂μ) ≤
      (∫ x,|F x-G x| ∂μ)+(∫ x,|μ[G | m] x-H x| ∂μ) := by
  let A := fun x => (μ[F | m] x-μ[G | m] x)
  let B := fun x => (μ[G | m] x-H x)
  have he : μ[fun x=>F x-G x | m] =ᵐ[μ] A := condExp_sub hf hg m
  have hA : Integrable (fun x=> |A x|) μ := (integrable_condExp.sub integrable_condExp).abs
  have hB : Integrable (fun x=> |B x|) μ := (integrable_condExp.sub hh).abs
  have hFG : (∫ x,|A x| ∂μ) ≤ ∫ x,|F x-G x| ∂μ := by
    have he' : (fun x=>|A x|) =ᵐ[μ] (fun x=>|μ[fun x=>F x-G x | m] x|) :=
      he.symm.mono (fun x hx=>congrArg abs hx)
    rw [integral_congr_ae he']
    exact integral_abs_condExp_le _
  have hLe : (∫ x,|μ[F | m] x-H x| ∂μ) ≤ ∫ x,|A x|+|B x| ∂μ := by
    apply integral_mono (integrable_condExp.sub hh).abs (hA.add hB)
    intro x
    change |μ[F | m] x-H x| ≤ |A x|+|B x|
    rw [← show A x+B x=μ[F | m] x-H x by simp [A,B]]
    exact abs_add_le _ _
  rw [integral_add hA hB] at hLe
  exact hLe.trans (add_le_add hFG le_rfl)

#print axioms unit_weighted_product_sub_le_abs_sum
#print axioms condExp_oneLevel_abs_budget
end Response.SATModel.EnergyBridge
