module

public import CriticalQueryTrueResidualForestCyclicOpenArcs
public import CriticalQueryTrueResidualForestInducedDecoration
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem forest_iterate_last_step (H : Finset V) (P : V→V→ℝ) (f : V→ℝ) (k : ℕ) :
    forestKernelIterate H P (forestKernelApply H P f) k=
      forestKernelIterate H P f (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [forestKernelIterate]; rw [ih]; rfl

omit [DecidableEq V] in
theorem forest_kernel_row_affine (P : V→V→ℝ) (hRow : ∀ x,∑ y,P x y=1)
    (f : V→ℝ) (c : ℝ) (k : ℕ) (x : V) :
    forestKernelIterate univ P (fun z=>c+f z) k x=
      c+forestKernelIterate univ P f k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [forestKernelIterate,forestKernelApply]
    simp_rw [ih,mul_add,sum_add_distrib,←sum_mul,hRow,one_mul]

omit [DecidableEq V] in
theorem forest_kernel_row_mono (P : V→V→ℝ) (hP : ∀ x y,0≤P x y)
    (f g : V→ℝ) (h : ∀ x,f x≤g x) (k : ℕ) (x : V) :
    forestKernelIterate univ P f k x≤forestKernelIterate univ P g k x := by
  induction k generalizing x with
  | zero => exact h x
  | succ k ih =>
    exact sum_le_sum (fun y _=>mul_le_mul_of_nonneg_left (ih y) (hP _ _))

theorem forest_kernel_row_sum_endpoints
    (P : V→V→ℝ) (f : V→ℝ) (k : ℕ) (x : V) :
    (∑ y,f y*forestKernelIterate univ P (forestPointAtom y) k x)=
      forestKernelIterate univ P f k x := by
  induction k generalizing x with
  | zero => simp [forestKernelIterate,forestPointAtom,mul_ite,sum_ite_eq,mul_one,mul_zero]
  | succ k ih =>
    simp only [forestKernelIterate,forestKernelApply,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    simp only [mul_left_comm (f _),←mul_sum,ih]

theorem forest_arc_chord_short_mass
    (G : SimpleGraph V) (P : V→V→ℝ) (b c : ℝ) (hc : 0≤c)
    (hP : ∀ x y,0≤P x y) (hCap : ∀ x y,P x y≤b) (hRow : ∀ x,∑ y,P x y=1)
    (hCD : ∀ x y,x≠y → (∑ z,if G.Adj y z then P x z else 0)≤c)
    (a : ℕ) (x : V) :
    (∑ y,if G.Adj x y then forestKernelIterate univ P (forestPointAtom y) (a+2) x else 0)≤b+c := by
  classical
  let f := fun y=>if G.Adj x y then (1:ℝ) else 0
  have hf : (∑ y,if G.Adj x y then forestKernelIterate univ P (forestPointAtom y) (a+2) x else 0)=
       ∑ y,f y*forestKernelIterate univ P (forestPointAtom y) (a+2) x := by
    apply sum_congr rfl
    intro y _
    unfold f
    split <;> simp
  rw [hf,forest_kernel_row_sum_endpoints,←forest_iterate_last_step]
  have hm (z : V) : forestKernelApply univ P f z≤c+forestPointAtom x z := by
    unfold forestKernelApply f forestPointAtom
    simp only [mul_ite,mul_one,mul_zero]
    by_cases hz : z=x
    · rw [ite_eq_left hz]
      refine le_trans ?_ (by linarith : (1:ℝ)≤c+1)
      rw [←hRow z]
      exact sum_le_sum (fun y _=>by
        by_cases h : G.Adj x y
        · rw [ite_eq_left h]
        · rw [ite_eq_right h]; exact hP _ _)
    · exact (hCD z x hz).trans_eq (by rw [ite_eq_right hz,add_zero])
  refine (forest_kernel_row_mono P hP _ _ hm (a+1) x).trans ?_
  rw [forest_kernel_row_affine P hRow]
  exact (add_le_add_right (forest_kernel_atom_return_cap univ P (fun x _ y _=>hP x y)
    (fun x _=>hRow x) b (fun x _ y _=>hCap x y) x (mem_univ x) a x (mem_univ x)) c).trans_eq (add_comm _ _)

theorem forest_kernel_pointwise_mix
    (P : V→V→ℝ) (w : V→ℝ) (δ : ℝ) (hδ : 0≤δ)
    (hRow : ∀ x,∑ y,P x y=1)
    (hStat : ∀ y,∑ x,w x*P x y=w y)
    (hw : ∀ x,0<w x) (hwt : ∑ x,w x=1)
    (hL2 : ∀ f : V→ℝ,(∑ x,w x*(forestKernelApply univ (fun a b=>P a b-w b) f x)^2)≤
      δ*(∑ x,w x*(f x)^2)) (k : ℕ) (x y : V) :
    |forestKernelIterate univ P (forestPointAtom y) k x-w y|≤
      Real.sqrt (δ^k*w y/w x) := by
  let Q := fun a b=>P a b-w b
  let f := fun z=>forestPointAtom y z-w y
  have hy (z : V) : w z*(f z)^2=
      w z*(if z=y then (1:ℝ)-2*w y else 0)+w z*(w y)^2 := by
    unfold f forestPointAtom
    split <;> ring
  have hY : (∑ z,w z*(f z)^2)≤w y := by
    simp_rw [hy,sum_add_distrib,←sum_mul,hwt,one_mul,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
    nlinarith only [sq_nonneg (w y)]
  have h := forest_kernel_l2_iterate (univ:Finset V) Q w f δ hδ hL2 k
  have hPt : w x*(forestKernelIterate univ Q f k x)^2 ≤
      ∑ z,w z*(forestKernelIterate univ Q f k z)^2 :=
    single_le_sum (fun z _=>mul_nonneg (hw z).le (sq_nonneg _)) (mem_univ x)
  have hs : (forestKernelIterate univ Q f k x)^2≤δ^k*w y/w x :=
    (le_div_iff₀ (hw x)).mpr (by
      rw [mul_comm _ (w x)]
      exact hPt.trans (h.trans (mul_le_mul_of_nonneg_left hY (pow_nonneg hδ _))))
  have hDec := (forest_kernel_centered_atom_iterate (univ:Finset V) P w (fun x _=>hRow x)
    (fun y _=>hStat y) hwt y (mem_univ y) k).1 x (mem_univ x)
  rw [hDec,add_sub_cancel_left]
  have hRoot := Real.sqrt_le_sqrt hs
  rwa [Real.sqrt_sq_eq_abs] at hRoot

end
end JSP960.CriticalQuery.FixedSample

