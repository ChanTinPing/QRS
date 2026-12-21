module

public import SATEnergyMeasuredPoisson
@[expose] public section

/-!
# From a pointwise last-clause bound to the true measured Poisson budget

The same old Poisson list appears on the left and in every term on the
right. For each old list remove the chosen clause, rather than replacing
the conditioned list by a fresh independent one. The only separate
input from the dynamics is the pointwise covering inequality on the
true report and its true proposal term.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open MeasureTheory Finset Response.SATModel

variable {A : Type*} [MeasurableSpace A] (ν : Measure A) [IsProbabilityMeasure ν]

variable (f : ∀ k, A × (Fin k → A) → ℝ)
variable (g p : ∀ k, (Fin k → A) → ℝ)

def conditionalListMark : (k : ℕ) → (Fin k → A) → ℝ
  | 0, _ => 0
  | k+1, a => ∑ i : Fin (k+1), f k (a i,Fin.removeNth i a)

omit [IsProbabilityMeasure ν] in
theorem integral_conditionalListMark (k : ℕ) :
    (∫ a, conditionalListMark f k a ∂piReport ν k) = totalMeasuredMark ν f k := by
  cases k with
  | zero => simp [conditionalListMark,totalMeasuredMark]
  | succ k => rfl

theorem integrable_conditionalListMark (k : ℕ)
    (hf : ∀ n, Integrable (f n) (ν.prod (piReport ν n))) :
    Integrable (conditionalListMark f k) (piReport ν k) := by
  cases k with
  | zero => exact integrable_const _
  | succ k =>
    exact integrable_finsetSum _ (fun i (_ : i ∈ (Finset.univ : Finset (Fin (k+1)))) =>
      real_integral_slot_integrable ν i (f k) (hf k))

theorem actual_poisson_last_clause
    {rate G P R : ℝ} (hr : 0 ≤ rate)
    (hg : ∀ k, Integrable (g k) (piReport ν k))
    (hp : ∀ k, Integrable (p k) (piReport ν k))
    (hf : ∀ n, Integrable (f n) (ν.prod (piReport ν n)))
    (cover : ∀ k a, g k a ≤ p k a + conditionalListMark f k a)
    (hG : HasSum (fun k => poissonWeight rate k * ∫ a,g k a ∂piReport ν k) G)
    (hP : HasSum (fun k => poissonWeight rate k * ∫ a,p k a ∂piReport ν k) P)
    (hR : HasSum (fun k => poissonWeight rate k * markedMeasuredMean ν f k) R) :
    G ≤ P+rate*R := by
  have hT := poisson_real_mark ν f rate hf hR
  rw [← hG.tsum_eq, ← (hP.add hT).tsum_eq]
  apply hG.summable.tsum_le_tsum _ (hP.add hT).summable
  intro k
  rw [← mul_add,← integral_conditionalListMark ν f k,
    ← integral_add (hp k) (integrable_conditionalListMark ν f k hf)]
  exact mul_le_mul_of_nonneg_left
    (integral_mono (hg k) ((hp k).add (integrable_conditionalListMark ν f k hf)) (cover k))
    (poisson_nonneg hr k)

#print axioms integral_conditionalListMark
#print axioms integrable_conditionalListMark
#print axioms actual_poisson_last_clause
end Response.SATModel.EnergyBridge
