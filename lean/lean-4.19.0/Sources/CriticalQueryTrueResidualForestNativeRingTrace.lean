module

public import CriticalQueryTrueResidualForestWalkTrace
public import CriticalQueryTrueResidualForestTiltedOperator
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*}

def forestWInner (H : Finset V) (w f g : V→ℝ) : ℝ := ∑ x∈H,w x*f x*g x

theorem forest_WInner_comm (H : Finset V) (w f g : V→ℝ) :
    forestWInner H w f g=forestWInner H w g f :=
  sum_congr rfl (fun _ _=>by ring)

theorem forest_WInner_adjoint (H : Finset V) (w : V→ℝ) (Q : V→V→ℝ)
    (hDB : ∀ x∈H,∀ y∈H,w x*Q x y=w y*Q y x) (f g : V→ℝ) :
    forestWInner H w f (forestKernelApply H Q g) =
      forestWInner H w (forestKernelApply H Q f) g := by
  rw [forest_WInner_comm H w (forestKernelApply H Q f) g]
  have he (f' g' : V→ℝ) :
      forestWInner H w f' (forestKernelApply H Q g')=forestWeightedPair H w Q f' g' := by
    unfold forestWInner forestWeightedPair forestExpect
    apply sum_congr rfl
    intro x hx
    ring
  rw [he,he]
  exact forest_weighted_pair_reversal H w Q hDB f g

theorem forest_kernel_iterate_time_add (H : Finset V) (Q : V→V→ℝ) (f : V→ℝ) (a b : ℕ) :
    forestKernelIterate H Q f (a+b)=forestKernelIterate H Q (forestKernelIterate H Q f b) a := by
  induction a with
  | zero => simp [forestKernelIterate]
  | succ a ih => rw [Nat.succ_add,forestKernelIterate,ih,forestKernelIterate]

theorem forest_WInner_adjoint_pow (H : Finset V) (w : V→ℝ) (Q : V→V→ℝ)
    (hDB : ∀ x∈H,∀ y∈H,w x*Q x y=w y*Q y x) (f g : V→ℝ) (k : ℕ) :
    forestWInner H w f (forestKernelIterate H Q g k) =
      forestWInner H w (forestKernelIterate H Q f k) g := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [forestKernelIterate,forest_WInner_adjoint H w Q hDB,ih]
    congr 1
    exact (forest_kernel_iterate_time_add H Q f k 1).symm

theorem forest_WInner_cauchy (H : Finset V) (w f g : V→ℝ) (hw : ∀ x∈H,0≤w x) :
    |forestWInner H w f g| ≤
      Real.sqrt (∑ x∈H,w x*(f x)^2)*Real.sqrt (∑ x∈H,w x*(g x)^2) := by
  let F := fun x=>Real.sqrt (w x)*|f x|
  let G := fun x=>Real.sqrt (w x)*|g x|
  have e (x : V) (hx : x∈H) : |w x*f x*g x|=F x*G x := by
    rw [abs_mul,abs_mul,abs_of_nonneg (hw x hx)]
    unfold F G
    rw [show √(w x)*|f x| *(√(w x)*|g x|)= (√(w x))^2*|f x| *|g x| by ring,Real.sq_sqrt (hw x hx)]
  have hF (x : V) (hx : x∈H) : F x^2=w x*(f x)^2 := by simp [F,mul_pow,Real.sq_sqrt (hw x hx)]
  have hG (x : V) (hx : x∈H) : G x^2=w x*(g x)^2 := by simp [G,mul_pow,Real.sq_sqrt (hw x hx)]
  unfold forestWInner
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_congr rfl e,←sum_congr rfl hF,←sum_congr rfl hG]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem forest_reversible_trace_six_budget
    [DecidableEq V] (H : Finset V) (P : V→V→ℝ) (w : V→ℝ)
    (δ : ℝ) (hδ : 0≤δ) (hRow : ∀ x∈H,∑ y∈H,P x y=1)
    (hStat : ∀ y∈H,∑ x∈H,w x*P x y=w y)
    (hw : ∀ x∈H,0<w x) (hwt : ∑ x∈H,w x=1)
    (hDB : ∀ x∈H,∀ y∈H,w x*P x y=w y*P y x)
    (hL2 : ∀ f : V→ℝ,(∑ x∈H,w x*(forestKernelApply H (fun a b=>P a b-w b) f x)^2)≤
      δ*(∑ x∈H,w x*(f x)^2)) (k : ℕ) :
    (∑ x∈H,|forestKernelIterate H P (forestPointAtom x) (k+6) x-w x|)≤
      Real.sqrt (δ^k)*(forestWalkTrace H P 6-1) := by
  let Q := fun a b=>P a b-w b
  have hv (x : V) (hx : x∈H) (y : V) (hy : y∈H) : w x*Q x y=w y*Q y x := by
    dsimp only [Q]
    rw [mul_sub,mul_sub,hDB x hx y hy,mul_comm (w x) (w y)]
  have hPoint (x : V) (hx : x∈H) :
      |forestKernelIterate H P (forestPointAtom x) (k+6) x-w x|≤
        Real.sqrt (δ^k)*(forestKernelIterate H P (forestPointAtom x) 6 x-w x) := by
    let f := fun y=>forestPointAtom x y-w x
    let g := forestKernelIterate H Q f 3
    have hCenter := forest_kernel_centered_atom_iterate H P w hRow hStat hwt x hx
    change ∀ j, (∀ y∈H,forestKernelIterate H P (forestPointAtom x) j y =
      w x+forestKernelIterate H Q f j y) ∧
      (∑ y∈H,w y*forestKernelIterate H Q f j y)=0 at hCenter
    have hDiag (j : ℕ) : forestWInner H w f (forestKernelIterate H Q f j) =
        w x*(forestKernelIterate H P (forestPointAtom x) j x-w x) := by
      rw [(hCenter j).1 x hx,add_sub_cancel_left]
      unfold forestWInner f forestPointAtom
      simp only [mul_sub,sub_mul,sum_sub_distrib,mul_ite,ite_mul,mul_one,zero_mul,mul_zero,sum_ite_eq',ite_eq_left hx]
      have he : (∑ y∈H,w y*w x*forestKernelIterate H Q f j y)=0 := by
        simp_rw [mul_comm (w _) (w x),mul_assoc,←mul_sum,(hCenter j).2,mul_zero]
      change w x*forestKernelIterate H Q f j x-(∑ y∈H,w y*w x*forestKernelIterate H Q f j y)=_
      rw [he,sub_zero]
      rfl
    have hp (j : ℕ) : forestWInner H w f (forestKernelIterate H Q f (j+6))=
      forestWInner H w g (forestKernelIterate H Q g j) := by
      rw [show j+6=3+(j+3) by omega,forest_kernel_iterate_time_add,
        forest_WInner_adjoint_pow H w Q hv,forest_kernel_iterate_time_add]
    have h6 (x' : V) : w x'*(g x')^2=w x'*g x'*g x' := by ring
    have h6' : (∑ y∈H,w y*(g y)^2)=
        w x*(forestKernelIterate H P (forestPointAtom x) 6 x-w x) := by
      simp_rw [h6]
      exact (hp 0).symm.trans (hDiag 6)
    have hC := forest_WInner_cauchy H w g (forestKernelIterate H Q g k)
      (fun y hy=>(hw y hy).le)
    have hK := forest_kernel_l2_iterate H Q w g δ hδ hL2 k
    have hG : 0≤∑ y∈H,w y*(g y)^2 := sum_nonneg (fun y hy=>mul_nonneg (hw y hy).le (sq_nonneg _))
    have h := hC.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hK) (Real.sqrt_nonneg _))
    rw [←hp k,hDiag,abs_mul,abs_of_pos (hw x hx),Real.sqrt_mul (pow_nonneg hδ _)] at h
    have hRe : Real.sqrt (∑ y∈H,w y*(g y)^2)*
        (Real.sqrt (δ^k)*Real.sqrt (∑ y∈H,w y*(g y)^2))=
        (Real.sqrt (δ^k))*(∑ y∈H,w y*(g y)^2) := by
      rw [show ∀ a b : ℝ,a*(b*a)=b*a^2 from fun a b=>by ring,Real.sq_sqrt hG]
    rw [hRe,h6',←mul_left_comm] at h
    exact le_of_mul_le_mul_left h (hw x hx)
  refine (sum_le_sum hPoint).trans_eq ?_
  rw [←mul_sum,sum_sub_distrib,hwt]
  rfl

#print axioms forest_reversible_trace_six_budget
#print axioms forest_WInner_adjoint_pow
#print axioms forest_WInner_cauchy
end
end JSP960.CriticalQuery.FixedSample
