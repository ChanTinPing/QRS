module

public import CriticalQueryTrueResidualForestMessageDepthBound
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {I X : Type*} [DecidableEq I]

theorem forest_degree_product_remainder (s : Finset I) (u : I→ℝ) (d : ℝ) :
    |(1+d)*(∏ j ∈ s,(1+u j))-1-d-∑ j ∈ s,u j| ≤
      Real.exp (|d|+∑ j ∈ s,|u j|) * (|d|+∑ j ∈ s,|u j|)^2 := by
  let e : I ↪ Option I := ⟨some, fun _ _ h => Option.some.inj h⟩
  let v : Option I→ℝ := fun o=>o.elim d u
  have hn : (none : Option I) ∉ s.map e := by
    simp [e]
  have H := forest_product_taylor_abs (insert none (s.map e)) v
  rw [prod_insert hn,sum_insert hn,sum_insert hn] at H
  simp only [prod_map,sum_map] at H
  change |(1+d)*(∏ j ∈ s,(1+u j))-1-(d+∑ j ∈ s,u j)| ≤ _ at H
  have he : (1+d)*(∏ j ∈ s,(1+u j))-1-d-∑ j ∈ s,u j =
      (1+d)*(∏ j ∈ s,(1+u j))-1-(d+∑ j ∈ s,u j) := by ring
  rw [he]
  exact H

omit [DecidableEq I] in
theorem forest_kernel_apply_abs (H : Finset X) (Q : X→X→ℝ) (f : X→ℝ)
    (B z : ℝ) (hz : 0≤z) (x : X) (hB : forestRowAbs H Q x≤B)
    (hf : ∀ y ∈ H, |f y|≤z) : |forestKernelApply H Q f x|≤B*z := by
  calc
    _ ≤ ∑ y ∈ H, |Q x y| * |f y| := by
      simpa only [forestKernelApply,abs_mul] using abs_sum_le_sum_abs (fun y=>Q x y*f y) H
    _ ≤ ∑ y ∈ H, |Q x y| * z :=
      sum_le_sum (fun y hy=>mul_le_mul_of_nonneg_left (hf y hy) (abs_nonneg _))
    _ = forestRowAbs H Q x*z := by unfold forestRowAbs; rw [sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hB hz

/-- For a trial sup bound on child messages, the normalized node has a
uniform linear surrogate. Its error is quadratic in the whole node's input
amplitude (not multiplied by tree depth). -/
theorem forest_message_local_defect (H : Finset X) (s : Finset I) (w : X→ℝ)
    (P : X→X→ℝ) (d : X→ℝ) (u : I→X→ℝ) (T B : ℝ) (x : X)
    (hT : 0≤T) (hB0 : 0≤B) (hw : ∀ y ∈ H,0≤w y) (hw1 : ∑ y ∈ H,w y=1)
    (hp : ∑ y ∈ H,P x y=1) (hB : forestRowAbs H (fun x y=>P x y-w y) x≤B)
    (hsize : ∀ y ∈ H, |d y|+∑ j ∈ s,|u j y|≤T)
    (hsmall : T+Real.exp T*T^2 ≤ 1/2) :
    let psi := fun y=>(1+d y)*∏ j ∈ s,(1+u j y)
    let Q := fun x y=>P x y-w y
    let lin := fun y=>d y+∑ j ∈ s,u j y
    |forestMessage H w P psi x-forestKernelApply H Q lin x| ≤
      B*(Real.exp T*T^2)+2*B*(T+Real.exp T*T^2)^2 := by
  dsimp only
  let psi := fun y=>(1+d y)*∏ j ∈ s,(1+u j y)
  let Q := fun x y=>P x y-w y
  let lin := fun y=>d y+∑ j ∈ s,u j y
  let rem := fun y=>psi y-1-d y-∑ j ∈ s,u j y
  let z := forestExpect H w psi
  let R := Real.exp T*T^2
  let J := T+R
  have hR : 0≤R := by unfold R; positivity
  have hJ : 0≤J := add_nonneg hT hR
  have hrem : ∀ y ∈ H, |rem y|≤R := by
    intro y hy
    have h := forest_degree_product_remainder s (fun j=>u j y) (d y)
    have he : rem y = (1+d y)*(∏ j ∈ s,(1+u j y))-1-d y-∑ j ∈ s,u j y := by
      unfold rem psi
      ring
    rw [he]
    apply h.trans
    have ha : 0 ≤ |d y|+∑ j ∈ s,|u j y| := add_nonneg (abs_nonneg _) (sum_nonneg (fun _ _=>abs_nonneg _))
    exact mul_le_mul (Real.exp_le_exp.mpr (hsize y hy))
      (pow_le_pow_left₀ ha (hsize y hy) 2) (sq_nonneg _) (Real.exp_nonneg _)
  have hl : ∀ y ∈ H, |lin y|≤T := fun y hy=>
    (abs_add_le _ _).trans ((add_le_add_right (abs_sum_le_sum_abs _ _) _).trans (hsize y hy))
  have hdev : ∀ y ∈ H, |psi y-1|≤J := by
    intro y hy
    have he : psi y-1 = lin y+rem y := by unfold rem lin; ring
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add (hl y hy) (hrem y hy))
  have hzErr : |z-1|≤J := by
    have he : z-1 = ∑ y ∈ H,w y*(psi y-1) := by
      simp only [z,forestExpect,mul_sub,mul_one,sum_sub_distrib,hw1]
    rw [he]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ y ∈ H,w y*J := by
        apply sum_le_sum
        intro y hy
        rw [abs_mul,abs_of_nonneg (hw y hy)]
        exact mul_le_mul_of_nonneg_left (hdev y hy) (hw y hy)
      _ = J := by rw [←sum_mul,hw1,one_mul]
  have hzlo : 1/2≤z := by
    have hn := (abs_le.mp hzErr).1
    change J≤1/2 at hsmall
    exact (show (1/2:ℝ) ≤ 1-J by linarith only [hsmall]).trans (by linarith only [hn])
  have hzpos : 0<z := by linarith only [hzlo]
  let m := forestMessage H w P psi x
  have hm : m = forestKernelApply H Q (fun y=>psi y-1) x / z := by
    rw [show m=forestKernelApply H Q psi x / z from forest_message_centered_kernel H w P psi x hzpos.ne']
    have hn : ∑ y ∈ H,Q x y = 0 := by unfold Q; rw [sum_sub_distrib,hp,hw1,sub_self]
    simp only [forestKernelApply,mul_sub,mul_one,sum_sub_distrib,hn,sub_zero]
  have hmAbs : |m|≤2*B*J := by
    rw [hm,abs_div,abs_of_pos hzpos]
    apply (div_le_iff₀ hzpos).2
    have ht := forest_kernel_apply_abs H Q (fun y=>psi y-1) B J hJ x hB hdev
    have hb := mul_nonneg hB0 hJ
    refine ht.trans ?_
    calc
      B*J = (1/2:ℝ)*(2*(B*J)) := by ring
      _ ≤ z*(2*(B*J)) := mul_le_mul_of_nonneg_right hzlo (by positivity)
      _ = _ := by ring
  have he : m - forestKernelApply H Q lin x =
      forestKernelApply H Q rem x+(1-z)*m := by
    have hre := forest_message_recurrence H w P s u d x hw1 hp hzpos.ne'
    change m = forestKernelApply H Q d x + (∑ j ∈ s,forestKernelApply H Q (u j) x) +
      forestKernelApply H Q rem x + (1-z)*m at hre
    have hlin : forestKernelApply H Q lin x =
        forestKernelApply H Q d x+(∑ j ∈ s,forestKernelApply H Q (u j) x) := by
      dsimp only [forestKernelApply,lin]
      rw [show (∑ y ∈ H,Q x y*(d y+∑ j ∈ s,u j y)) =
          ∑ y ∈ H,Q x y*d y + ∑ y ∈ H,Q x y*(∑ j ∈ s,u j y) from by
        simp only [mul_add,sum_add_distrib]]
      congr 1
      simp only [mul_sum]
      exact sum_comm
    rw [hlin]
    linarith only [hre]
  change |m-forestKernelApply H Q lin x| ≤ B*R+2*B*J^2
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add (forest_kernel_apply_abs H Q rem B R hR x hB hrem) ?_)
  rw [abs_mul,abs_sub_comm 1 z]
  exact (mul_le_mul hzErr hmAbs (abs_nonneg _) hJ).trans_eq (by ring)

end
end JSP960.CriticalQuery.FixedSample
