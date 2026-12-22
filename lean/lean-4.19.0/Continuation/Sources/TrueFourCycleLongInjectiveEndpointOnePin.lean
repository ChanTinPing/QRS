module

public import TrueFourCycleLongInjectiveEndpointDiscard
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset
open scoped BigOperators
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def longInjectiveFinHeadTail (m : ℕ) : (Fin (m+1) → I) ≃ I × (Fin m→I) :=
  { toFun := fun u=>(u 0,Fin.tail u)
    invFun := fun a=>Fin.cons a.1 a.2
    left_inv := fun u=>Fin.cons_self_tail u
    right_inv := fun a=>by simp }

theorem longInjective_endpoint_one_pin (K : Matrix I I ℝ) (m : ℕ)
    (x p z : I) (j : Fin m) :
    (∑ f : Fin m→I, (if f j=p then longInjectiveEndpointWord K m x z f else 0)) =
      (K^(j.val+1)) x p * (K^(m-j.val)) p z := by
  induction m generalizing x with
  | zero => exact j.elim0
  | succ m hm =>
    refine Fin.cases ?_ (fun i=>?_) j
    · have E := Fintype.sum_equiv (longInjectiveFinHeadTail (I:=I) m)
        (fun f : Fin (m+1)→I=> if f 0=p then longInjectiveEndpointWord K (m+1) x z f else 0)
        (fun a : I×(Fin m→I)=> if a.1=p then K x a.1*longInjectiveEndpointWord K m a.1 z a.2 else 0)
        (fun _=>rfl)
      rw [E,Fintype.sum_prod_type]
      simp only [Fin.val_zero,zero_add,pow_one,Nat.sub_zero]
      calc
        _ = ∑ y : I, (if y=p then K x y*(K^(m+1)) y z else 0) := by
          apply sum_congr rfl
          intro y _
          by_cases h : y=p
          · simp only [h,ite_true,←Finset.mul_sum,longInjective_endpoint_word_sum]
          · simp only [h,ite_false,Finset.sum_const_zero]
        _ = _ := by simp
    · have E := Fintype.sum_equiv (longInjectiveFinHeadTail (I:=I) m)
        (fun f : Fin (m+1)→I=> if f i.succ=p then longInjectiveEndpointWord K (m+1) x z f else 0)
        (fun a : I×(Fin m→I)=> if a.2 i=p then K x a.1*longInjectiveEndpointWord K m a.1 z a.2 else 0)
        (fun _=>rfl)
      rw [E,Fintype.sum_prod_type]
      have hE (y : I) :
          (∑ f : Fin m→I,(if f i=p then K x y*longInjectiveEndpointWord K m y z f else 0)) =
          K x y * ((K^(i.val+1)) y p * (K^(m-i.val)) p z) := by
        rw [←hm y i,Finset.mul_sum]
        simp only [mul_ite,mul_zero]
      simp_rw [hE,←mul_assoc]
      rw [←Finset.sum_mul,←Matrix.mul_apply,←pow_succ']
      simp only [Fin.val_succ,Nat.succ_sub_succ_eq_sub]

end
end JSP960.TrueFourCycle
