module

public import ERWarningProjection
@[expose] public section

/-! Conditional history weights of the continuing child. Summing
over the parent removes its deterministic history builder. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {k n : ℕ} {J : Type} (hk : 2 ≤ k)

def exteriorFee (k : ℕ) (u : Inputs n) :=
  avoiding k 2 (inputs u) / ER.Z k (inputs u)

include hk in
theorem fee_cont : Continuous (@exteriorFee n k) := by
  have hv : Continuous (fun u : Inputs n => avoiding k 2 (inputs u)) := by
    simp only [avoiding,inputs,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
    refine continuous_finsetProd
      (f := fun x (u : Fin n → UnitInterval) =>
        1 - ((2 : ℕ) : ℝ) * (1 - (u x : ℝ)) / k)
      (Finset.univ : Finset (Fin n)) ?_
    intro i _
    fun_prop
  exact Continuous.div hv (continuous_Z hk n) fun u => (z_pos hk u).ne'

theorem tail_cont (b : Fin (n+1)) : Continuous (fun u : Inputs (n+1) => tail b u) :=
  continuous_pi fun i => continuous_apply (b.succAbove i)

def child (k : ℕ) (B : (Fin (n+1) → J) → J) (c : Fin (n+1)) (q z : J)
    (h : Fin (n+1) → J) (u : Inputs (n+1)) :=
  if B h = q ∧ h c = z then (u c).val * exteriorFee k (tail c u) else 0

include hk in
theorem child_cont (B : (Fin (n+1) → J) → J) (c : Fin (n+1)) (q z : J)
    (h : Fin (n+1) → J) : Continuous (child k B c q z h) := by
  unfold child
  split
  · exact (continuous_subtypeVal.comp (continuous_apply c)).mul ((fee_cont hk).comp (tail_cont c))
  exact continuous_const

include hk in
theorem child_nonneg (B : (Fin (n+1) → J) → J) (c : Fin (n+1)) (q z : J)
    (h : Fin (n+1) → J) (u : Inputs (n+1)) : 0 ≤ child k B c q z h u := by
  unfold child
  split
  · exact mul_nonneg (u c).property.1 (div_nonneg
      (avoiding_bounds hk _ (inputs_mem _)).2.1 (z_pos hk _).le)
  exact le_rfl

variable [Fintype J] (ν : Probe.Law J) (U : J → ER.Law)

include hk in
theorem child_sum {P : ER.Law} (mix : Mixture ν U P)
    (B : (Fin (n+1) → J) → J) (c : Fin (n+1)) (z : J) :
    (∑ q, raw ν U (child k B c q z)) =
      ν.w z * (wild (U z) * Macro.outsideCost k P n) := by
  let F (_ : Fin n → J) (u : Inputs n) (t : UnitInterval) := t.val * exteriorFee k u
  have cf (h) : Continuous (fun x : Inputs n × UnitInterval => F h x.1 x.2) :=
    (continuous_subtypeVal.comp continuous_snd).mul ((fee_cont hk).comp continuous_fst)
  rw [← raw_sum ν U univ _ (fun i h => child_cont hk B c i z h)]
  refine Eq.trans ?_ ((raw_pick ν U c z F cf).trans ?_)
  · apply congrArg (raw ν U)
    funext h u
    by_cases he : h c = z <;> simp [child,he,F]
  simp only [F,integral_mul_const,raw_scale,raw_project ν U mix _ (fee_cont hk)]
  rfl

#print axioms child_sum
end Response.ERLower.WordKernel
