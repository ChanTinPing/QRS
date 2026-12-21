module

public import Response.SAT.Powers
@[expose] public section
open MeasureTheory Real Finset
noncomputable section
namespace Response.SAT

def bin (s i : ℕ) : ℝ := (-1)^i * (s.choose i : ℝ)
def reversePowers (m : ℕ → ℕ → ℝ) (s t : ℕ) : ℝ :=
  ∑ i ∈ range (s+1), ∑ j ∈ range (t+1), bin s i * bin t j * m i j

theorem bin_formula (x : ℝ) (s : ℕ) :
    (1-x)^s = ∑ i ∈ range (s+1), bin s i * x^i := by
  rw [sub_eq_neg_add,add_pow]
  apply sum_congr rfl
  intro i _
  rw [one_pow,neg_pow]
  unfold bin
  ring

def fail (μ : ChannelLaw) (s t : ℕ) :=
  ∫ x, (1-x.2.val)^s * (1-x.1.val)^t ∂μ.toMeasure

theorem fail_eq (μ : ChannelLaw) (s t : ℕ) :
    fail μ s t = reversePowers (mixed μ) s t := by
  have he (x : Input) : (1-x.2.val)^s * (1-x.1.val)^t =
      ∑ i ∈ range (s+1), ∑ j ∈ range (t+1), bin s i * bin t j * mono i j x := by
    rw [bin_formula,bin_formula,Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    unfold mono
    ring
  have hi (i j : ℕ) : Integrable (fun x => bin s i * bin t j * mono i j x) μ.toMeasure :=
    (compact_int (mono_cont i j)).const_mul _
  simp only [fail,he,reversePowers]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [integral_const_mul,mixed]

theorem pair_mixed (μ ν : ChannelLaw) (s t : ℕ) :
    mixed (pushPair avoid_cont μ ν) s t =
      reversePowers (fun i j => mixed μ i j * mixed ν i j) s t := by
  simp only [← mult_mixed, ← fail_eq]
  have hh : (pushPair avoid_cont μ ν).toMeasure = (coupled μ ν).map (pairWith avoid) := rfl
  have hg : (pushPair mult_cont μ ν).toMeasure = (coupled μ ν).map (pairWith mult) := rfl
  have hc : Continuous (fun x : Input => (1-x.2.val)^s * (1-x.1.val)^t) := by fun_prop
  rw [mixed,fail,hh,hg,integral_map (pair_cont avoid_cont).measurable.aemeasurable
    (mono_cont s t).aestronglyMeasurable, integral_map (pair_cont mult_cont).measurable.aemeasurable
    hc.aestronglyMeasurable]
  rfl

end Response.SAT
