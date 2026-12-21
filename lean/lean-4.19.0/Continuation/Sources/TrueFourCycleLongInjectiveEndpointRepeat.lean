module

public import TrueFourCycleLongInjectiveEndpointOnePin
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Exact marked repeated coordinate split: left reaches the mark,
the central word returns to it, and the right reaches the same
prescribed terminal endpoint. Neither endpoint is freed. -/
theorem longInjective_endpoint_repeat_exact (K : Matrix I I ℝ) (m : ℕ) (x z : I)
    (i j : Fin m) (hij : i.val<j.val) :
    (∑ f : Fin m→I, (if f i=f j then longInjectiveEndpointWord K m x z f else 0)) =
     ∑ y : I,(K^(i.val+1)) x y * (K^(j.val-i.val)) y y * (K^(m-j.val)) y z := by
  induction m generalizing x with
  | zero => exact i.elim0
  | succ m hm =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact False.elim (Nat.lt_irrefl _ hij)
      | succ j =>
        have E := Fintype.sum_equiv (longInjectiveFinHeadTail (I:=I) m)
          (fun f : Fin (m+1)→I=> if f 0=f j.succ then longInjectiveEndpointWord K (m+1) x z f else 0)
          (fun a : I×(Fin m→I)=> if a.1=a.2 j then K x a.1*longInjectiveEndpointWord K m a.1 z a.2 else 0)
          (fun _=>rfl)
        rw [E,Fintype.sum_prod_type]
        simp only [Fin.val_zero,Fin.val_succ,zero_add,pow_one,Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
        apply sum_congr rfl
        intro y _
        have H : (∑ f : Fin m→I, (if y=f j then K x y*longInjectiveEndpointWord K m y z f else 0)) =
            K x y * ∑ f : Fin m→I,(if f j=y then longInjectiveEndpointWord K m y z f else 0) := by
          rw [Finset.mul_sum]
          apply sum_congr rfl
          intro f _
          by_cases hEq : f j=y
          · simp [hEq]
          · simp [hEq,Ne.symm hEq]
        rw [H,longInjective_endpoint_one_pin]
        ring
    | succ i =>
      cases j using Fin.cases with
      | zero => simp at hij
      | succ j =>
        have h : i.val<j.val := Nat.lt_of_succ_lt_succ hij
        have E := Fintype.sum_equiv (longInjectiveFinHeadTail (I:=I) m)
          (fun f : Fin (m+1)→I=> if f i.succ=f j.succ then longInjectiveEndpointWord K (m+1) x z f else 0)
          (fun a : I×(Fin m→I)=> if a.2 i=a.2 j then K x a.1*longInjectiveEndpointWord K m a.1 z a.2 else 0)
          (fun _=>rfl)
        rw [E,Fintype.sum_prod_type]
        have hf (v : I) :
            (∑ f : Fin m→I, (if f i=f j then K x v*longInjectiveEndpointWord K m v z f else 0)) =
            ∑ y : I,(K x v*(K^(i.val+1)) v y)*(K^(j.val-i.val)) y y*(K^(m-j.val)) y z := by
          calc
            _ = K x v * (∑ f : Fin m→I,
                  (if f i=f j then longInjectiveEndpointWord K m v z f else 0)) := by
                rw [Finset.mul_sum]
                exact sum_congr rfl (fun f _=>by split <;> simp_all)
            _ = _ := by
              rw [hm v i j h,Finset.mul_sum]
              exact sum_congr rfl (fun _ _=>by ring)
        simp_rw [hf]
        rw [sum_comm]
        simp only [Fin.val_succ,Nat.succ_sub_succ_eq_sub]
        apply sum_congr rfl
        intro y _
        rw [←Finset.sum_mul,←Finset.sum_mul,←Matrix.mul_apply,←pow_succ']

end
end JSP960.TrueFourCycle
