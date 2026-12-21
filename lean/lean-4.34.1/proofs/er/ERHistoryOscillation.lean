module

public import ERHistoryDispersion
@[expose] public section

/-! Telescope through the ordered list, replacing each random input
by its own conditional mean. Each term keeps the full product of
the remaining one-colour absence probabilities. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Real Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {k n l : ℕ}

theorem crush_read (R : ArrayLaw n) (f : Inputs n → ℝ) :
    (∫ u, f u ∂ER.joint (crushed ∘ R)) = f (centre ∘ R) := by
  have ae : ∀ᵐ u ∂ER.joint (crushed ∘ R), ∀ i, u i = centre (R i) := by
    rw [ae_all_iff]
    intro i
    unfold ER.joint
    rw [ProbabilityMeasure.toMeasure_pi]
    have h : ∀ᵐ x ∂(crushed (R i)).toMeasure, x = centre (R i) := by simp [crushed]
    exact (Measure.tendsto_eval_ae_ae (μ:=fun j => (crushed (R j)).toMeasure)
      (i:=i)).eventually h
  have eq := integral_congr_ae (f:=f) (g:=fun _ => f (centre ∘ R))
    (ae.mono fun _ h => congrArg f (funext h))
  simpa using eq

def bill (k : ℕ) (R : ArrayLaw (n+1)) (i : Fin (n+1)) :=
  variationFactor k 1 (deviation (R i)) * ∏ j, missOne k (R (i.succAbove j))

theorem replace_list (hk : 3 ≤ k) (R : ArrayLaw (n+1)) {f : UnitInterval → ℝ}
    (cf : Continuous f) (hl : LipTest f 1) :
    |outputTest (by omega : 2 ≤ k) R f -
      f (message (by omega : 2 ≤ k) (centre ∘ R))| ≤ ∑ i, bill k R i := by
  have hk' : 2 ≤ k := by omega
  let A (m : ℕ) : ArrayLaw (n+1) := fun i => if i.val < m then R i else crushed (R i)
  let g (m : ℕ) := outputTest hk' (A m) f
  have step (i : Fin (n+1)) : |g (i.val+1) - g i.val| ≤ bill k R i := by
    have same : dropInput (A (i.val+1)) i = dropInput (A i.val) i := by
      funext j
      have ne := Fin.succAbove_ne i j
      simp only [A,dropInput]
      split_ifs <;> first | rfl | omega
    have hi : A (i.val+1) i = R i := by simp [A]
    have lo : A i.val i = crushed (R i) := by simp [A]
    unfold g
    rw [message_split hk' _ i cf,message_split hk' (A i.val) i cf,same,hi,lo]
    refine (background_charge hk (dropInput (A i.val) i) (R i) cf hl).trans_eq ?_
    unfold bill
    congr 1
    apply prod_congr rfl
    intro j _
    unfold dropInput A missOne
    split <;> simp [crushed_mean]
  have est := (abs_sum_le_sum_abs (fun i : Fin (n+1) => g (i.val+1) - g i.val) univ).trans
    (sum_le_sum fun i _ => step i)
  rw [Fin.sum_univ_eq_sum_range (fun i => g (i+1) - g i),sum_range_sub] at est
  have top : A (n+1) = R := by funext i; simp [A,i.isLt]
  have bot : A 0 = crushed ∘ R := by funext i; simp [A]
  have eq : g 0 = f (message hk' (centre ∘ R)) := by
    rw [show g 0 = outputTest hk' (A 0) f from rfl,bot]
    exact crush_read R (fun u => f (message hk' u))
  rw [eq] at est
  simpa only [g,top] using est

theorem node_bound (hk : 3 ≤ k) {J : Type} (U : J → ER.Law)
    (j : Macro.Z l) (h : Fin j.val → J) (n : ℕ) (e : j.val = n+1) :
    deviation (messageLaw (by omega : 2 ≤ k) U (⟨j,h⟩ : Layer J l)) ≤
      2 * ∑ i, bill k (fun t : Fin (n+1) => U (h (Fin.cast e.symm t))) i := by
  rcases j with ⟨j,b⟩
  change j = n+1 at e
  subst j
  let R : ArrayLaw (n+1) := U ∘ h
  have hk' : 2 ≤ k := by omega
  let a := (message hk' (centre ∘ R)).val
  let f (t : UnitInterval) := |t.val - a|
  have cf : Continuous f := by unfold f; fun_prop
  have hl : LipTest f 1 := by
    intro x y
    simpa [f] using abs_abs_sub_abs_le_abs_sub (x.val - a) (y.val - a)
  have read := replace_list hk R cf hl
  have zero : f (message hk' (centre ∘ R)) = 0 := by simp [f,a]
  rw [zero,sub_zero] at read
  refine (deviation_le _ a).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  unfold messageLaw
  rw [ProbabilityMeasure.toMeasure_map,integral_map
    (continuous_message hk' _).measurable.aemeasurable cf.aestronglyMeasurable]
  exact (le_abs_self _).trans read

#print axioms node_bound
end Response.ERLower.WordKernel
