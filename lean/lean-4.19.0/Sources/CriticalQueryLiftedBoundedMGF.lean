module

public import CriticalQueryCanonicalScheduleMGF
@[expose] public section

/-! A bounded finite-law MGF for use under a truncated count lift.
The cap is needed only on positive-mass readouts. -/
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {X : Type*} [Fintype X]

theorem pathMean_supported_abs_le (P : FiniteLaw X) (f : X→ℝ) (b : ℝ)
    (hf : ∀ x,0<P.mass x→|f x|≤b) : |pathMean P f|≤b := by
  unfold pathMean
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul,abs_of_nonneg (P.nonneg _)]
  calc
    _ ≤ ∑ x,P.mass x*b := by
      apply sum_le_sum
      intro x _
      by_cases h : 0<P.mass x
      · exact mul_le_mul_of_nonneg_left (hf x h) h.le
      · have hz : P.mass x=0:=le_antisymm (le_of_not_gt h) (P.nonneg x)
        simp [hz]
    _=b := by rw [←sum_mul,P.total,one_mul]

theorem pathMean_bounded_centered_exp (P : FiniteLaw X) (f : X→ℝ) (b θ : ℝ)
    (hf : ∀ x,0<P.mass x→|f x|≤b)
    (hθ : |θ| *(2*b)≤1) :
    pathMean P (fun x=>Real.exp (θ*(f x-pathMean P f))) ≤ Real.exp (4*θ^2*b^2) := by
  let m := pathMean P f
  have hm : |m|≤b := pathMean_supported_abs_le P f b hf
  have hA (x : X) (hx : 0<P.mass x) : |f x-m|≤2*b :=
    (abs_sub _ _).trans (by linarith [hf x hx])
  have hE (x : X) (hx : 0<P.mass x) :
      Real.exp (θ*(f x-m))≤1+θ*(f x-m)+4*θ^2*b^2 := by
    have h0 : |θ*(f x-m)|≤1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hA x hx) (abs_nonneg _)).trans hθ
    have h1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le h0)).2
    have h2 : (f x-m)^2≤(2*b)^2 := by
      obtain ⟨hL,hR⟩:=abs_le.mp (hA x hx)
      nlinarith [mul_nonneg (show 0≤2*b-(f x-m) by linarith) (show 0≤2*b+(f x-m) by linarith)]
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg θ)
    nlinarith
  change (∑ x,P.mass x*Real.exp (θ*(f x-m))) ≤ _
  calc
    _ ≤ ∑ x,P.mass x*(1+θ*(f x-m)+4*θ^2*b^2) := by
      apply sum_le_sum
      intro x _
      by_cases hx : 0<P.mass x
      · exact mul_le_mul_of_nonneg_left (hE x hx) hx.le
      · have hz : P.mass x=0:=le_antisymm (le_of_not_gt hx) (P.nonneg x)
        simp [hz]
    _ = 1+4*θ^2*b^2 := by
      have h (x : X) : P.mass x*(1+θ*(f x-m)+4*θ^2*b^2)=
          P.mass x+θ*(P.mass x*f x-P.mass x*m)+P.mass x*(4*θ^2*b^2) := by ring
      simp only [h,sum_add_distrib,←mul_sum,sum_sub_distrib,←sum_mul,P.total,one_mul,
        show (∑ x,P.mass x*f x)=m by rfl,sub_self,mul_zero,add_zero]
    _ ≤ Real.exp (4*θ^2*b^2) := by simpa only [add_comm] using Real.add_one_le_exp (4*θ^2*b^2)

#print axioms pathMean_bounded_centered_exp
end
end JSP960.CriticalQuery.Predictable

