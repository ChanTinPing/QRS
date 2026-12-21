module

public import BookPrivateCavitySameMFibers
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def cycleWeight (B : V → V → ℝ) (a b c d : V) : ℝ := B a b*B b c*B c d*B d a

def distinctCycle (a b c d : V) : Prop :=
  a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d

instance (a b c d : V) : Decidable (distinctCycle a b c d) := by
  unfold distinctCycle
  infer_instance

omit [Fintype V] in
theorem cycleWeight_split (B : V → V → ℝ) (hZ : ∀ v,B v v=0) (a b c d : V) :
    cycleWeight B a b c d =
      (if distinctCycle a b c d then cycleWeight B a b c d else 0) +
      (if a=c then cycleWeight B a b c d else 0) +
      (if b=d then cycleWeight B a b c d else 0) -
      (if a=c ∧ b=d then cycleWeight B a b c d else 0) := by
  by_cases h : a=c
  · by_cases k : b=d
    · simp [h,k,distinctCycle]
    · simp [h,k,distinctCycle]
  by_cases k : b=d
  · simp [h,k,distinctCycle]
  simp only [h,k,and_false,ite_false,add_zero,sub_zero]
  split
  · rfl
  · rename_i hn
    simp only [distinctCycle,ne_eq,h,k,not_false_eq_true,true_and,and_true,not_and,not_not] at hn
    unfold cycleWeight
    by_cases h₁ : a=b
    · simp [h₁,hZ]
    by_cases h₂ : a=d
    · simp [h₂,hZ]
    by_cases h₃ : b=c
    · simp [h₃,hZ]
    have h₄ := hn h₁ h₂ h₃
    simp [h₄,hZ]

noncomputable def signedC4 (B : V → V → ℝ) : ℝ :=
  (∑ a,∑ b,∑ c,∑ d, if distinctCycle a b c d then cycleWeight B a b c d else 0)/8

noncomputable def walk4 (B : V → V → ℝ) : ℝ := ∑ a,∑ b,∑ c,∑ d,cycleWeight B a b c d

theorem rw_first_repeat (B : V → V → ℝ) (hS : ∀ a b,B a b=B b a) :
    (∑ a,∑ b,∑ c,∑ d, if a=c then cycleWeight B a b c d else 0) =
      ∑ a,(∑ b,(B a b)^2)^2 := by
  apply Finset.sum_congr rfl
  intro a _
  calc
    _ = ∑ b,∑ d,(B a b)^2*(B a d)^2 := by
      apply Finset.sum_congr rfl
      intro b _
      simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
        (f:=fun c d => if a=c then cycleWeight B a b c d else 0)]
      simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      apply Finset.sum_congr rfl
      intro d _
      unfold cycleWeight
      rw [hS b a,hS d a]
      ring
    _ = _ := by simp_rw [←Finset.mul_sum,←Finset.sum_mul,pow_two]

theorem rw_second_repeat (B : V → V → ℝ) (hS : ∀ a b,B a b=B b a) :
    (∑ a,∑ b,∑ c,∑ d, if b=d then cycleWeight B a b c d else 0) =
      ∑ b,(∑ a,(B b a)^2)^2 := by
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  calc
    _ = ∑ a, ∑ c, (B b a)^2*(B b c)^2 := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
      unfold cycleWeight
      rw [hS a b,hS c b]
      ring
    _ = _ := by simp_rw [←Finset.mul_sum,←Finset.sum_mul,pow_two]

theorem rw_both_repeat (B : V → V → ℝ) (hS : ∀ a b,B a b=B b a) :
    (∑ a,∑ b,∑ c,∑ d, if a=c ∧ b=d then cycleWeight B a b c d else 0) =
      ∑ a,∑ b,(B a b)^4 := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp_rw [ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  unfold cycleWeight
  rw [hS b a]
  ring

theorem walk4_eq_signedC4 (B : V → V → ℝ) (hZ : ∀ v,B v v=0) (hS : ∀ a b,B a b=B b a) :
    walk4 B=8*signedC4 B+2*(∑ a,(∑ b,(B a b)^2)^2)-(∑ a,∑ b,(B a b)^4) := by
  have h :
      walk4 B = ∑ a,∑ b,∑ c,∑ d,
          ((if distinctCycle a b c d then cycleWeight B a b c d else 0) +
          (if a=c then cycleWeight B a b c d else 0) +
          (if b=d then cycleWeight B a b c d else 0) -
          (if a=c ∧ b=d then cycleWeight B a b c d else 0)) := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    exact cycleWeight_split B hZ a b c d
  rw [h]
  simp_rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [rw_first_repeat B hS,rw_second_repeat B hS,rw_both_repeat B hS]
  unfold signedC4
  ring

end JSP960.BookPrivateCavity.SameM
