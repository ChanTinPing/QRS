module

public import CriticalQueryActualLateNativeCyclicDebt
public import CriticalQueryTrueResidualForestActualAverageSqrt
public import CriticalQueryTrueResidualForestActualOriginalStoppedCost
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem native_stopped_weighted_cost_constant (G : SimpleGraph X) [DecidableRel G.Adj]
    (T : CanonicalCursor X) (W K N : ℕ) (a : ℝ) (ha : 0≤a) :
    nativeStoppedWeightedCost G T W K N (fun _ _=>a)≤a := by
  unfold nativeStoppedWeightedCost
  rw [native_stop_cost_as_single_horizon_mean]
  unfold pathMean
  calc
    _ ≤ ∑ w,(orderedTrueTape G W N T).mass w*a := by
      apply sum_le_sum
      intro w _
      apply mul_le_mul_of_nonneg_left _ (FiniteLaw.nonneg _ w)
      unfold nativeCostOnFirstLateEmpty
      split
      · exact ha
      · split
        · exact le_rfl
        · exact ha
    _ = _ := by rw [←sum_mul,FiniteLaw.total,one_mul]

theorem native_stopped_weighted_cost_add (G : SimpleGraph X) [DecidableRel G.Adj]
    (T : CanonicalCursor X) (W K N : ℕ)
    (f g : (j : ℕ)→Path (IntegerAction W×OrderedArrival W X) j→ℝ) :
    nativeStoppedWeightedCost G T W K N (fun j w=>f j w+g j w)=
      nativeStoppedWeightedCost G T W K N f+nativeStoppedWeightedCost G T W K N g := by
  unfold nativeStoppedWeightedCost
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold pathMean
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro w _
  dsimp only
  split_ifs <;> ring

theorem native_stopped_weighted_cost_smul (G : SimpleGraph X) [DecidableRel G.Adj]
    (T : CanonicalCursor X) (W K N : ℕ) (c : ℝ)
    (f : (j : ℕ)→Path (IntegerAction W×OrderedArrival W X) j→ℝ) :
    nativeStoppedWeightedCost G T W K N (fun j w=>c*f j w)=c*nativeStoppedWeightedCost G T W K N f := by
  unfold nativeStoppedWeightedCost
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  unfold pathMean
  rw [mul_sum]
  apply sum_congr rfl
  intro w _
  dsimp only
  split_ifs <;> ring

theorem native_stopped_weighted_sqrt (G : SimpleGraph X) [DecidableRel G.Adj]
    (T : CanonicalCursor X) (W K N : ℕ)
    (a : (j : ℕ)→Path (IntegerAction W×OrderedArrival W X) j→ℝ)
    (ha : ∀ j w,0≤a j w) :
    nativeStoppedWeightedCost G T W K N (fun j w=>Real.sqrt (a j w))≤
      Real.sqrt (nativeStoppedWeightedCost G T W K N a) := by
  unfold nativeStoppedWeightedCost
  rw [native_stop_cost_as_single_horizon_mean,native_stop_cost_as_single_horizon_mean]
  have hEq (w : Path (IntegerAction W×OrderedArrival W X) N) :
      nativeCostOnFirstLateEmpty K N (fun j w=>Real.sqrt (a j w)) w=
        Real.sqrt (nativeCostOnFirstLateEmpty K N a w) := by
    unfold nativeCostOnFirstLateEmpty
    split
    · rw [Real.sqrt_zero]
    · split
      · rfl
      · exact Real.sqrt_zero.symm
  rw [show nativeCostOnFirstLateEmpty K N (fun j w=>Real.sqrt (a j w))=
    (fun w=>Real.sqrt (nativeCostOnFirstLateEmpty K N a w)) from funext hEq]
  exact forest_average_sqrt_subprobability (orderedTrueTape G W N T).mass
    (nativeCostOnFirstLateEmpty K N a) (FiniteLaw.nonneg _) (fun w=>by
      unfold nativeCostOnFirstLateEmpty
      split
      · exact le_rfl
      · split
        · exact ha _ _
        · exact le_rfl) (le_of_eq (FiniteLaw.total _))

#print axioms native_stopped_weighted_sqrt
end
end JSP960.CriticalQuery.FixedSample

