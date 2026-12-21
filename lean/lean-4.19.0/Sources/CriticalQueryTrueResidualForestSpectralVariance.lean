module

public import CriticalQueryTrueResidualForestSpectralTransfer
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

/-- Transfer signed unweighted adjacency mixing on the actual hole to the
degree-stationary branching kernel. This uses cancellation in A−qJ, so
order-one pointwise codegree variability does not make the premise false. -/
theorem forest_host_spectral_transfer_variance (H : Finset X) (A : X→X→ℝ) (D ℓ : ℝ)
    (hD : 0<D) (hN : 0<(H.card:ℝ))
    (hav : ∑ y ∈ H,forestHostDegree H A y=(H.card:ℝ)*D)
    (hmin : ∀ x ∈ H,D/2≤forestHostDegree H A x)
    (hOp : ∀ f : X→ℝ,
      (∑ x ∈ H,(forestKernelApply H (fun x y=>A x y/D-1/(H.card:ℝ)) f x)^2) ≤
        ℓ^2*(∑ x ∈ H,(f x)^2)) (f : X→ℝ) :
    forestExpect H (forestHostStationary H A) (fun x=>
      (forestKernelApply H (fun x y=>forestHostTransition H A x y-forestHostStationary H A y) f x)^2) ≤
        (12*ℓ^2+18*forestUniformMean H (fun x=>(1-forestHostDegree H A x/D)^2))*forestExpect H (forestHostStationary H A) (fun x=>(f x)^2) := by
  let w := forestHostStationary H A
  let Q := fun x y=>forestHostTransition H A x y-w y
  let B := fun x y=>A x y/D-1/(H.card:ℝ)
  let r := fun x=>forestHostDegree H A x/D
  let a := fun x=>D/forestHostDegree H A x
  let σ := forestExpect H w (fun x=>f x^2)
  let g := forestKernelApply H B f
  let U := fun x=>a x*g x
  let V := fun x=>(a x*(1-r x))*forestUniformMean H f
  let W := forestUniformMean H (fun x=>(1-r x)*f x)
  let v := forestUniformMean H (fun x=>(1-r x)^2)
  have hd : ∀ x ∈ H,0<forestHostDegree H A x := fun x hx=>(half_pos hD).trans_le (hmin x hx)
  have hZ : 0<∑ y ∈ H,forestHostDegree H A y := by rw [hav]; positivity
  have hw : ∀ x ∈ H,0≤w x := fun x hx=>div_nonneg (hd x hx).le hZ.le
  have hw1 : ∑ x ∈ H,w x=1 := forest_host_stationary_sum H A hZ.ne'
  have ha : ∀ x ∈ H,0≤a x ∧ a x≤2 := by
    intro x hx
    exact ⟨div_nonneg hD.le (hd x hx).le,
      (div_le_iff₀ (hd x hx)).2 (by linarith only [hmin x hx])⟩
  have hσ : ∀ z : X→ℝ,forestUniformMean H (fun x=>z x^2)≤
      2*forestExpect H w (fun x=>z x^2) :=
    forest_host_uniform_variance_compare H A D hD hN hav hmin
  have hU : forestExpect H w (fun x=>U x^2)≤4*ℓ^2*σ := by
    have he : ∀ x ∈ H,w x*U x^2=a x*g x^2/(H.card:ℝ) := by
      intro x hx
      dsimp only [U,w,a]
      rw [forestHostStationary,hav]
      field_simp [hD.ne',hN.ne',(hd x hx).ne']; ring
    have hg : forestUniformMean H (fun x=>g x^2)≤ℓ^2*forestUniformMean H (fun x=>f x^2) := by
      unfold forestUniformMean
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right (hOp f) hN.le
    calc
      _ = ∑ x ∈ H,a x*g x^2/(H.card:ℝ) := sum_congr rfl he
      _ ≤ ∑ x ∈ H,2*g x^2/(H.card:ℝ) :=
        sum_le_sum (fun x hx=>div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (ha x hx).2 (sq_nonneg _)) hN.le)
      _ = 2*forestUniformMean H (fun x=>g x^2) := by rw [forestUniformMean,←sum_div,←mul_sum,mul_div_assoc]
      _ ≤ 2*(ℓ^2*(2*σ)) := mul_le_mul_of_nonneg_left
        (hg.trans (mul_le_mul_of_nonneg_left (hσ f) (sq_nonneg _))) (by norm_num)
      _ = _ := by ring
  have hv : 0≤v := div_nonneg (sum_nonneg (fun x _=>sq_nonneg (1-r x))) hN.le
  have hV : forestExpect H w (fun x=>V x^2)≤4*v*σ := by
    let M := forestUniformMean H f
    have hM : M^2≤2*σ := (forest_uniform_mean_square H f hN).trans (hσ f)
    have hInt : (∑ x∈H,a x*(1-r x)^2/(H.card:ℝ))≤2*v := by
      apply (sum_le_sum (fun x hx=>div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (ha x hx).2 (sq_nonneg (1-r x))) hN.le)).trans_eq
      unfold v forestUniformMean
      rw [←sum_div,←mul_sum,mul_div_assoc]
    have he : ∀ x∈H,w x*V x^2=(a x*(1-r x)^2/(H.card:ℝ))*M^2 := by
      intro x hx
      dsimp only [V,w,a,M]
      rw [forestHostStationary,hav]
      field_simp [hD.ne',hN.ne',(hd x hx).ne']; ring
    change (∑ x∈H,w x*V x^2)≤_
    rw [sum_congr rfl he,←sum_mul]
    calc
      _≤(2*v)*M^2 := mul_le_mul_of_nonneg_right hInt (sq_nonneg _)
      _≤(2*v)*(2*σ) := mul_le_mul_of_nonneg_left hM (by positivity)
      _=_ := by ring
  have hW : W^2≤2*v*σ := by
    have Hcs := Finset.sum_mul_sq_le_sq_mul_sq H (fun x=>1-r x) f
    have hCS : W^2≤v*forestUniformMean H (fun x=>f x^2) := by
      unfold W v forestUniformMean
      rw [div_pow,←mul_div_mul_comm]
      simpa only [pow_two] using (div_le_div_of_nonneg_right Hcs (sq_nonneg (H.card:ℝ)))
    exact (hCS.trans (mul_le_mul_of_nonneg_left (hσ f) hv)).trans_eq (by ring)
  have hEq : ∀ x ∈ H,forestKernelApply H Q f x=U x+V x+W := by
    intro x hx
    exact forest_host_centered_apply_decomp H A D hD.ne' hN.ne' hav f x (hd x hx).ne'
  change (∑ x ∈ H,w x*(forestKernelApply H Q f x)^2)≤(12*ℓ^2+18*v)*σ
  calc
    _ ≤ ∑ x ∈ H,w x*(3*(U x^2+V x^2+W^2)) := by
      apply sum_le_sum
      intro x hx
      rw [hEq x hx]
      exact mul_le_mul_of_nonneg_left
        (by nlinarith only [sq_nonneg (U x-V x),sq_nonneg (U x-W),sq_nonneg (V x-W)]) (hw x hx)
    _ = 3*(forestExpect H w (fun x=>U x^2)+forestExpect H w (fun x=>V x^2)+W^2) := by
      have hs : ∀ g : X→ℝ, (∑ x ∈ H,w x*(3*g x))=3*(∑ x ∈ H,w x*g x) := by
        intro g
        rw [mul_sum]
        exact sum_congr rfl (fun x hx=>by ring)
      have hconst : (∑ x ∈ H,w x*W^2)=W^2 := by rw [←sum_mul,hw1,one_mul]
      simp only [forestExpect,hs,mul_add,sum_add_distrib,hconst]
    _ ≤ _ := by nlinarith only [hU,hV,hW]

end
end JSP960.CriticalQuery.FixedSample

