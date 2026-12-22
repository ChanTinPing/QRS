module

-- Unverified source: finite reference-only gate comparison.
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
@[expose] public section

/-! A weighted gate fold for the *actual-to-proxy* comparison, not the
proxy-to-private Duhamel estimate. The output triangle weights may
depend on the time at which the estimate is requested, but are fixed
throughout the inner history integral. -/
namespace JSP960.TrueFourCycle
open Finset MeasureTheory intervalIntegral
open scoped BigOperators Interval
noncomputable section
variable {I T : Type*} [Fintype I] [Fintype T] [DecidableEq I]

def rawProxyWeightedRow (f : T→Fin 3→I) (c : T→ℝ) (a : I) : ℝ :=
  ∑ z ∈ (Finset.univ : Finset (T×Fin 3)).filter (fun z => f z.1 z.2 = a), c z.1

theorem raw_proxy_weighted_incidence_sum (f : T→Fin 3→I) (c : T→ℝ) (x : I→ℝ) :
    (∑ t,∑ i,c t*x (f t i)) = ∑ a,rawProxyWeightedRow f c a*x a := by
  let g (z : T×Fin 3) := f z.1 z.2
  let u (z : T×Fin 3) := c z.1 * x (g z)
  have hFlat : (∑ t,∑ i,c t*x (f t i)) = ∑ z : T×Fin 3,u z := by
    change _ = ∑ z : T×Fin 3,c z.1*x (f z.1 z.2)
    rw [Fintype.sum_prod_type]
  rw [hFlat,←Finset.sum_fiberwise Finset.univ g u]
  apply Finset.sum_congr rfl
  intro a _
  unfold rawProxyWeightedRow
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z hz
  have h : g z = a := (Finset.mem_filter.mp hz).2
  show c z.1 * x (g z) = c z.1*x a
  rw [h]

/-- Each sibling role is an actual permutation of that same triangle's
three positions. This obtains a factor three, rather than replacing
every sibling sum by three copies of the whole triangle. -/
theorem raw_proxy_weighted_cyclic_sum (c : T→ℝ) (l r : T→Equiv.Perm (Fin 3))
    (A : T→Fin 3→ℝ) :
    (∑ t,∑ i,c t*(A t (l t i)+2*A t (r t i))) =
      3*(∑ t,∑ i,c t*A t i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have hL : (∑ i : Fin 3,A t (l t i))=∑ i : Fin 3,A t i :=
    Equiv.sum_comp (l t) (A t)
  have hR : (∑ i : Fin 3,A t (r t i))=∑ i : Fin 3,A t i :=
    Equiv.sum_comp (r t) (A t)
  calc
    _ = c t*((∑ i : Fin 3,A t (l t i))+2*(∑ i : Fin 3,A t (r t i))) := by
      simp only [mul_add,Finset.mul_sum,Finset.sum_add_distrib]
    _ = _ := by rw [hL,hR,←Finset.mul_sum]; ring

theorem raw_proxy_weighted_history_fold
    (f : T→Fin 3→I) (c : T→ℝ) (hc : ∀ t,c t∈Set.Icc (0:ℝ) 1)
    (l r : T→Equiv.Perm (Fin 3)) {R α u : ℝ}
    (hR : ∀ a,rawProxyWeightedRow f c a≤R) (hα : 0≤α) (hu : 0≤u)
    (δ : ℝ→I→ℝ) (G : ℝ→T→Fin 3→ℝ) (E : T→Fin 3→ℝ)
    (hδ : ∀ a,Continuous (fun s=>δ s a)) (hG : ∀ t i,Continuous (fun s=>G s t i))
    (hE : ∀ t i,0≤E t i)
    (hLocal : ∀ t i, |G u t i| ≤ 2*E t i+2*α*|δ u (f t i)|+
      2*(∫ s in (0:ℝ)..u,
        (|δ s (f t (l t i))|+|G s t (l t i)|)+2*(|δ s (f t (r t i))|+|G s t (r t i)|))) :
    let X := fun s=>∑ a,|δ s a|
    let W := fun s=>∑ t,∑ i,c t*|G s t i|
    W u≤2*(∑ t,∑ i,E t i)+2*α*R*X u+6*(∫ s in (0:ℝ)..u,R*X s+W s) := by
  intro X W
  let A (s : ℝ) (t : T) (i : Fin 3) := |δ s (f t i)|+|G s t i|
  let B (s : ℝ) (t : T) (i : Fin 3) := A s t (l t i)+2*A s t (r t i)
  have hInc (s : ℝ) : (∑ t,∑ i,c t*|δ s (f t i)|)≤R*X s := by
    rw [raw_proxy_weighted_incidence_sum f c (fun a : I=>|δ s a|)]
    unfold X
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a _=>mul_le_mul_of_nonneg_right (hR a) (abs_nonneg (δ s a))
  have hAC (t : T) (i : Fin 3) : Continuous (fun s=>A s t i) :=
    (hδ _).abs.add (hG t i).abs
  have hBC (t : T) (i : Fin 3) : Continuous (fun s=>c t*B s t i) :=
    continuous_const.mul ((hAC t (l t i)).add (continuous_const.mul (hAC t (r t i))))
  have hHist :
      (∑ t,∑ i,c t*(∫ s in (0:ℝ)..u,B s t i)) =
        ∫ s in (0:ℝ)..u,∑ t,∑ i,c t*B s t i := by
    simp only [←intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro t _
      rw [intervalIntegral.integral_finsetSum]
      exact fun i _=>(hBC t i).intervalIntegrable 0 u
    · exact fun t _=>(continuous_finsetSum _ (fun i _=>hBC t i)).intervalIntegrable 0 u
  have hNow (s : ℝ) : (∑ t,∑ i,c t*B s t i)≤3*(R*X s+W s) := by
    unfold B
    rw [raw_proxy_weighted_cyclic_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    unfold A W
    simp only [mul_add,Finset.sum_add_distrib]
    exact add_le_add_left (hInc s) _
  have hWin :
      (∫ s in (0:ℝ)..u,∑ t,∑ i,c t*B s t i) ≤ 3*(∫ s in (0:ℝ)..u,R*X s+W s) := by
    have hLeftC : Continuous (fun s=>∑ t,∑ i,c t*B s t i) :=
      continuous_finsetSum _ (fun t _=>continuous_finsetSum _ (fun i _=>hBC t i))
    have hXC : Continuous X := continuous_finsetSum _ (fun a _=>(hδ a).abs)
    have hWC : Continuous W :=
      continuous_finsetSum _ (fun t _=>continuous_finsetSum _ (fun i _=>continuous_const.mul (hG t i).abs))
    rw [←intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hu (hLeftC.intervalIntegrable 0 u)
      ((continuous_const.mul ((continuous_const.mul hXC).add hWC)).intervalIntegrable 0 u)
      (fun s _=>hNow s)
  have hTotal : W u ≤ 2*(∑ t,∑ i,c t*E t i)+2*α*(∑ t,∑ i,c t*|δ u (f t i)|)+
      2*(∑ t,∑ i,c t*(∫ s in (0:ℝ)..u,B s t i)) := by
    unfold W
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro t _
    apply Finset.sum_le_sum
    intro i _
    refine (mul_le_mul_of_nonneg_left (hLocal t i) (hc t).1).trans_eq ?_
    change c t*(2*E t i+2*α*|δ u (f t i)|+2*(∫ s in (0:ℝ)..u,B s t i)) = _
    ring
  have hSumE : (∑ t,∑ i,c t*E t i) ≤ ∑ t,∑ i,E t i :=
    Finset.sum_le_sum (fun t _=>Finset.sum_le_sum (fun i _=>
      (mul_le_mul_of_nonneg_right (hc t).2 (hE t i)).trans_eq (one_mul _)))
  have hTwo : 0 ≤ (2:ℝ)*α := mul_nonneg (by norm_num) hα
  rw [hHist] at hTotal
  refine hTotal.trans ((add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hSumE (by norm_num))
    (mul_le_mul_of_nonneg_left (hInc u) hTwo))
    (mul_le_mul_of_nonneg_left hWin (by norm_num))).trans_eq ?_)
  ring

#print axioms raw_proxy_weighted_history_fold
end
end JSP960.TrueFourCycle
