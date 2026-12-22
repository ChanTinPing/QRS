module

public import CriticalQueryTrueResidualForestKernelPower
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [DecidableEq V]

def forestPointAtom (x y : V) : ℝ := if y=x then 1 else 0

def forestWalkTrace (H : Finset V) (P : V→V→ℝ) (l : ℕ) : ℝ :=
  ∑ x∈H,forestKernelIterate H P (forestPointAtom x) l x

theorem forest_kernel_centered_atom_iterate
    (H : Finset V) (P : V→V→ℝ) (w : V→ℝ)
    (hRow : ∀ x∈H,∑ y∈H,P x y=1)
    (hStat : ∀ y∈H,∑ x∈H,w x*P x y=w y)
    (hw : ∑ x∈H,w x=1)
    (x : V) (hx : x∈H) :
    let Q := fun a b=>P a b-w b
    ∀ l, (∀ y∈H,forestKernelIterate H P (forestPointAtom x) l y =
      w x+forestKernelIterate H Q (fun z=>forestPointAtom x z-w x) l y) ∧
      (∑ y∈H,w y*forestKernelIterate H Q (fun z=>forestPointAtom x z-w x) l y)=0 := by
  let Q := fun a b=>P a b-w b
  let f := fun z=>forestPointAtom x z-w x
  change ∀ l, (∀ y∈H,forestKernelIterate H P (forestPointAtom x) l y =
    w x+forestKernelIterate H Q f l y) ∧
    (∑ y∈H,w y*forestKernelIterate H Q f l y)=0
  intro l
  induction l with
  | zero =>
      simp only [forestKernelIterate]
      constructor
      · intro y _; unfold f; ring
      · unfold f forestPointAtom
        simp only [mul_sub,sum_sub_distrib,←sum_mul,hw,one_mul,mul_ite,mul_one,mul_zero]
        rw [sum_ite_eq',ite_eq_left hx,sub_self]
  | succ l ih =>
      let g := forestKernelIterate H Q f l
      constructor
      · intro y hy
        simp only [forestKernelIterate,forestKernelApply]
        calc
          _ = ∑ z∈H,P y z*(w x+g z) :=
            sum_congr rfl (fun z hz=>by rw [ih.1 z hz])
          _ = w x+(∑ z∈H,Q y z*g z) := by
            simp only [mul_add,sum_add_distrib,←sum_mul,hRow y hy,one_mul,Q,sub_mul,sum_sub_distrib]
            rw [ih.2,sub_zero]
      · change (∑ y∈H,w y*∑ z∈H,Q y z*g z)=0
        simp only [mul_sum,←mul_assoc]
        rw [sum_comm]
        simp_rw [←sum_mul,Q,mul_sub,sum_sub_distrib,←sum_mul,hw,one_mul]
        exact sum_eq_zero (fun z hz=>by rw [hStat z hz,sub_self,zero_mul])

theorem forest_walk_trace_mixing
    (H : Finset V) (P : V→V→ℝ) (w : V→ℝ) (δ : ℝ) (hδ : 0≤δ)
    (hRow : ∀ x∈H,∑ y∈H,P x y=1)
    (hStat : ∀ y∈H,∑ x∈H,w x*P x y=w y)
    (hw : ∀ x∈H,0<w x) (hwt : ∑ x∈H,w x=1)
    (hL2 : ∀ f : V→ℝ,(∑ x∈H,w x*(forestKernelApply H (fun a b=>P a b-w b) f x)^2)≤
      δ*(∑ x∈H,w x*(f x)^2)) (l : ℕ) :
    |forestWalkTrace H P l-1|≤(H.card:ℝ)*Real.sqrt (δ^l) := by
  let Q := fun a b=>P a b-w b
  let f := fun x y=>forestPointAtom x y-w x
  have hAtom (x : V) (hx : x∈H) : (∑ y∈H,w y*(f x y)^2)≤w x := by
    have e (y : V) : w y*(f x y)^2=
        w y*(if y=x then (1:ℝ)-2*w x else 0)+w y*(w x)^2 := by
      unfold f forestPointAtom
      split <;> ring
    simp_rw [e,sum_add_distrib,←sum_mul,hwt,one_mul,mul_ite,mul_zero,sum_ite_eq',ite_eq_left hx]
    nlinarith only [sq_nonneg (w x)]
  have hPoint (x : V) (hx : x∈H) : |forestKernelIterate H Q (f x) l x|≤Real.sqrt (δ^l) := by
    have h := forest_kernel_l2_iterate H Q w (f x) δ hδ hL2 l
    have hTerm : w x*(forestKernelIterate H Q (f x) l x)^2≤
        ∑ y∈H,w y*(forestKernelIterate H Q (f x) l y)^2 :=
      single_le_sum (fun y hy=>mul_nonneg (hw y hy).le (sq_nonneg _)) hx
    have hSq : (forestKernelIterate H Q (f x) l x)^2≤δ^l := by
      apply le_of_mul_le_mul_left _ (hw x hx)
      exact hTerm.trans (h.trans ((mul_le_mul_of_nonneg_left (hAtom x hx) (pow_nonneg hδ l)).trans_eq (mul_comm _ _)))
    have hS := Real.sqrt_le_sqrt hSq
    rwa [Real.sqrt_sq_eq_abs] at hS
  have hRewrite (x : V) (hx : x∈H) := (forest_kernel_centered_atom_iterate H P w hRow hStat hwt x hx l).1 x hx
  unfold forestWalkTrace
  rw [sum_congr rfl hRewrite,sum_add_distrib,hwt,add_sub_cancel_left]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hPoint).trans_eq (by rw [sum_const,nsmul_eq_mul]))

end
end JSP960.CriticalQuery.FixedSample

