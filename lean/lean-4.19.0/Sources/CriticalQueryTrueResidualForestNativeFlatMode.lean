module

public import CriticalQueryTrueResidualForestNativeRayleighRMS
public import CriticalQueryTrueResidualForestKernelPower
public import CriticalQueryTrueResidualForestSixthWalk
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V]

theorem forest_positive_mode_flat_by_iterates
    (A : V→V→ℝ) (φ : V→ℝ)
    (lo hi δ : ℝ) (hlo : 0≤lo) (hhi : 0≤hi) (hδ : 0≤δ)
    (hA : ∀ x y,0≤A x y) (hSym : ∀ x y,A x y=A y x)
    (hRow : ∀ x,lo≤(∑ y,A x y) ∧ (∑ y,A x y)≤hi)
    (hφ : forestKernelApply univ A φ=φ)
    (hMean : 0<∑ x,φ x)
    (hOp : ∀ f : V→ℝ,forestInner univ φ f=0 →
      forestSq univ (forestKernelApply univ A f)≤δ*forestSq univ f)
    (j : ℕ) (hSmall : δ^j*(Fintype.card V:ℝ)≤1/16)
    (hLow : 3/4≤lo^j) (hHigh : hi^j≤7/4) :
    ∃ ψ : V→ℝ, (∀ x,1/2≤ψ x ∧ ψ x≤2) ∧ forestKernelApply univ A ψ=ψ := by
  let S := forestSq univ φ
  let t : ℝ := ∑ x,φ x
  have hS : 0<S := by
    have ht := sum_mul_sq_le_sq_mul_sq (univ:Finset V) φ (fun _=> (1:ℝ))
    simp only [mul_one,one_pow,sum_const,nsmul_eq_mul,card_univ] at ht
    change t^2≤S*(Fintype.card V:ℝ) at ht
    exact pos_of_mul_pos_left ((sq_pos_of_pos hMean).trans_le ht) (Nat.cast_nonneg _)
  let a := t/S
  let ψ := fun x=>a*φ x
  let g := fun x=>1-ψ x
  let T (k : ℕ) := forestKernelIterate univ A g k
  let W (k : ℕ) := forestKernelIterate univ A (fun _=>1) k
  have ha : a*S=t := div_mul_cancel₀ _ hS.ne'
  have hψ : forestKernelApply univ A ψ=ψ := by
    funext x
    unfold ψ forestKernelApply
    have he (y : V) : A x y*(a*φ y)=a*(A x y*φ y) := by ring
    simp only [he,←mul_sum]
    change a*forestKernelApply univ A φ x=a*φ x
    rw [hφ]
  have hg : forestInner univ φ g=0 := by
    unfold forestInner g ψ
    simp only [mul_sub,mul_one,←mul_assoc,←pow_two,sum_sub_distrib]
    have he (x : V) : φ x*a*φ x=a*φ x^2 := by ring
    simp only [he,←mul_sum,←show S=∑ x,φ x^2 from rfl,ha,←show t=∑ x,φ x from rfl,sub_self]
  have hgSq : forestSq univ g≤(Fintype.card V:ℝ) := by
    unfold forestSq g ψ
    have h (x : V) : (1-a*φ x)^2=1-2*a*φ x+a^2*φ x^2 := by ring
    simp only [h,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one]
    have he : a^2*S=a*t := by nlinarith only [congrArg (fun x=>a*x) ha]
    have ht : 0≤a*t := mul_nonneg (div_nonneg hMean.le hS.le) hMean.le
    change (Fintype.card V:ℝ)-2*a*t+a^2*S≤_
    linarith only [he,ht]
  have ho (k : ℕ) : forestInner univ φ (T k)=0 := by
    induction k with
    | zero => exact hg
    | succ k ih =>
      change forestInner univ φ (forestKernelApply univ A (T k))=0
      rw [←forest_inner_symmetric_kernel _ _ (fun x _ y _=>hSym x y),hφ,ih]
  have he (k : ℕ) : forestSq univ (T k)≤δ^k*(Fintype.card V:ℝ) := by
    induction k with
    | zero => simpa only [T,forestKernelIterate,pow_zero,one_mul] using hgSq
    | succ k ih =>
      change forestSq univ (forestKernelApply univ A (T k))≤_
      exact (hOp _ (ho k)).trans ((mul_le_mul_of_nonneg_left ih hδ).trans_eq (by rw [pow_succ]; ring))
  have hW (k : ℕ) (x : V) : lo^k≤W k x ∧ W k x≤hi^k := by
    induction k generalizing x with
    | zero => simp [W,forestKernelIterate]
    | succ k ih =>
      change lo^(k+1)≤(∑ y,A x y*W k y) ∧ (∑ y,A x y*W k y)≤hi^(k+1)
      have hl := sum_le_sum (s:=(univ:Finset V)) (fun y _=>mul_le_mul_of_nonneg_left (ih y).1 (hA x y))
      have hu := sum_le_sum (s:=(univ:Finset V)) (fun y _=>mul_le_mul_of_nonneg_left (ih y).2 (hA x y))
      rw [←sum_mul] at hl hu
      constructor
      · calc
          _ = lo*lo^k := by rw [pow_succ,mul_comm]
          _ ≤ (∑ y,A x y)*lo^k := mul_le_mul_of_nonneg_right (hRow x).1 (pow_nonneg hlo _)
          _ ≤ _ := hl
      · exact hu.trans ((mul_le_mul_of_nonneg_right (hRow x).2 (pow_nonneg hhi _)).trans_eq
          (by rw [pow_succ,mul_comm]))
  have hEq (k : ℕ) (x : V) : W k x=T k x+ψ x := by
    induction k generalizing x with
    | zero =>
      change 1=(1-ψ x)+ψ x
      ring
    | succ k ih =>
      change forestKernelApply univ A (W k) x=forestKernelApply univ A (T k) x+ψ x
      have h : (∑ y,A x y*W k y)=(∑ y,A x y*T k y)+(∑ y,A x y*ψ y) := by
        simp_rw [ih]
        simp only [mul_add,sum_add_distrib]
      change forestKernelApply univ A (W k) x=forestKernelApply univ A (T k) x+
        forestKernelApply univ A ψ x at h
      simpa only [hψ] using h
  have hP (x : V) : |T j x|≤1/4 := by
    have h := single_le_sum (s:=(univ:Finset V)) (f:=fun y=>(T j y)^2)
      (fun _ _=>sq_nonneg _) (mem_univ x)
    have ht := h.trans ((he j).trans hSmall)
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1/4)).mp
    rw [sq_abs]
    exact ht.trans_eq (by norm_num)
  refine ⟨ψ,?_,hψ⟩
  intro x
  have hl := hLow.trans (hW j x).1
  have hu := (hW j x).2.trans hHigh
  rw [hEq] at hl hu
  constructor <;> linarith only [hl,hu,(abs_le.mp (hP x)).1,(abs_le.mp (hP x)).2]

#print axioms forest_positive_mode_flat_by_iterates
end
end JSP960.CriticalQuery.FixedSample

