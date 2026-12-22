module

public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
@[expose] public section

/-! Chain rule on a genuinely measurable scan of the finite search
history. The per-step bill is always measured using the original
prefix distribution; report letters are not assumed finite. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory ProbabilityTheory InformationTheory Finset
namespace Response.SATModel.ReverseReport

variable {A : Type} [MeasurableSpace A]

abbrev LiveHistory (A : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => LiveHistory A n × A

instance liveHistory_measurable : (n : ℕ) → MeasurableSpace (LiveHistory A n)
  | 0 => inferInstanceAs (MeasurableSpace Unit)
  | n+1 => @Prod.instMeasurableSpace (LiveHistory A n) A (liveHistory_measurable n) inferInstance

def markedTrace (K : ∀ n,Kernel (LiveHistory A n) A) : (n : ℕ) → Measure (LiveHistory A n)
  | 0 => Measure.dirac ()
  | n+1 => markedTrace K n ⊗ₘ K n

instance markedTrace_probability (K : ∀ n,Kernel (LiveHistory A n) A) [∀ n,IsMarkovKernel (K n)]
    (n : ℕ) : IsProbabilityMeasure (markedTrace K n) := by
  induction n with
  | zero => change IsProbabilityMeasure (Measure.dirac ()); infer_instance
  | succ n ih => change IsProbabilityMeasure (markedTrace K n ⊗ₘ K n); infer_instance

def paidHistoryStep (K L : ∀ n, Kernel (LiveHistory A n) A) (n : ℕ) : ℝ≥0∞ :=
  klDiv (markedTrace K n ⊗ₘ K n) (markedTrace K n ⊗ₘ L n)

theorem markedTrace_kl_sum
    (K L : ∀ n,Kernel (LiveHistory A n) A)
    [∀ n,IsMarkovKernel (K n)] [∀ n,IsMarkovKernel (L n)] (n : ℕ) :
    klDiv (markedTrace K n) (markedTrace L n)=∑ j∈range n,paidHistoryStep K L j := by
  induction n with
  | zero => simp [markedTrace,klDiv_self]
  | succ n ih =>
      rw [markedTrace,markedTrace,klDiv_compProd_eq_add,ih,sum_range_succ]
      rfl

theorem markedTrace_kl_forget
    (K L : ∀ n,Kernel (LiveHistory A n) A)
    [∀ n,IsMarkovKernel (K n)] [∀ n,IsMarkovKernel (L n)]
    {B : Type*} [MeasurableSpace B] (n : ℕ) {f : LiveHistory A n→B} (hf : Measurable f)
    (c : ℕ → ℝ≥0∞) (hC : ∀ j<n,paidHistoryStep K L j≤c j) :
    klDiv (Measure.map f (markedTrace K n)) (Measure.map f (markedTrace L n)) ≤
      ∑ j∈range n,c j := by
  refine (klDiv_map_le _ _ hf).trans ?_
  rw [markedTrace_kl_sum]
  exact sum_le_sum (fun j hj => hC j (mem_range.mp hj))

#print axioms markedTrace_kl_sum
#print axioms markedTrace_kl_forget
end Response.SATModel.ReverseReport

