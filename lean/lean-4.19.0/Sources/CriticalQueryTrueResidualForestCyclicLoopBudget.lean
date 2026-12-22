module

public import CriticalQueryTrueResidualForestWalkTrace
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem forest_kernel_atom_iterate_nonneg
    (H : Finset V) (P : V→V→ℝ) (hP : ∀ x∈H,∀ y∈H,0≤P x y)
    (z : V) (l : ℕ) (x : V) (hx : x∈H) :
    0≤forestKernelIterate H P (forestPointAtom z) l x := by
  induction l generalizing x with
  | zero => unfold forestKernelIterate forestPointAtom; split <;> norm_num
  | succ l ih => exact sum_nonneg (fun y hy=>mul_nonneg (hP x hx y hy) (ih y hy))

theorem forest_kernel_atom_return_cap (H : Finset V) (P : V→V→ℝ)
    (hP : ∀ x∈H,∀ y∈H,0≤P x y) (hRow : ∀ x∈H,∑ y∈H,P x y=1)
    (b : ℝ) (hCap : ∀ x∈H,∀ y∈H,P x y≤b) (z : V) (hz : z∈H)
    (l : ℕ) (x : V) (hx : x∈H) :
    forestKernelIterate H P (forestPointAtom z) (l+1) x≤b := by
  induction l generalizing x with
  | zero =>
    simp only [forestKernelIterate,forestKernelApply,forestPointAtom,
      mul_ite,mul_one,mul_zero,sum_ite_eq',ite_eq_left hz]
    exact hCap x hx z hz
  | succ l ih =>
    change (∑ y∈H,P x y*forestKernelIterate H P (forestPointAtom z) (l+1) y)≤b
    exact (sum_le_sum (fun y hy=>mul_le_mul_of_nonneg_left (ih y hy) (hP x hx y hy))).trans_eq
      (by rw [←sum_mul,hRow x hx,one_mul])

/-- A repeated position splits the closed walk into two loops: this is the
budget after that combinatorial decomposition. One sufficiently long arc
contributes a near-unit trace; the other pays the genuine one-step cap. -/
theorem forest_two_loop_return_budget
    (H : Finset V) (P : V→V→ℝ) (w : V→ℝ) (b δ : ℝ) (hδ : 0≤δ) (hb : 0≤b)
    (hP : ∀ x∈H,∀ y∈H,0≤P x y) (hCap : ∀ x∈H,∀ y∈H,P x y≤b)
    (hRow : ∀ x∈H,∑ y∈H,P x y=1)
    (hStat : ∀ y∈H,∑ x∈H,w x*P x y=w y)
    (hw : ∀ x∈H,0<w x) (hwt : ∑ x∈H,w x=1)
    (hL2 : ∀ f : V→ℝ,(∑ x∈H,w x*(forestKernelApply H (fun a b=>P a b-w b) f x)^2)≤
      δ*(∑ x∈H,w x*(f x)^2)) (a c : ℕ) :
    (∑ x∈H,forestKernelIterate H P (forestPointAtom x) (a+1) x*
      forestKernelIterate H P (forestPointAtom x) c x)≤
      b*(1+(H.card:ℝ)*Real.sqrt (δ^c)) := by
  have hTrace := forest_walk_trace_mixing H P w δ hδ hRow hStat hw hwt hL2 c
  have ht : forestWalkTrace H P c≤1+(H.card:ℝ)*Real.sqrt (δ^c) := by
    linarith only [(abs_le.mp hTrace).2]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hb)
  unfold forestWalkTrace
  rw [mul_sum]
  exact sum_le_sum (fun x hx=>mul_le_mul_of_nonneg_right
    (forest_kernel_atom_return_cap H P hP hRow b hCap x hx a x hx)
    (forest_kernel_atom_iterate_nonneg H P hP x c x hx))

end
end JSP960.CriticalQuery.FixedSample

