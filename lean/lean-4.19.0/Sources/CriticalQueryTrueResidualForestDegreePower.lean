module

public import CriticalQueryTrueResidualForestBranchL2
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X : Type*}

theorem forest_degree_power_l2 (H : Finset X) (w r : X→ℝ) (k : ℕ) (T : ℝ)
    (hT : 0≤T) (hw : ∀ x ∈ H,0≤w x)
    (hsize : ∀ x ∈ H,(k:ℝ)*|r x-1|≤T) :
    forestL2 H w (fun x=>r x^k-1) ≤
      (1+Real.exp T*T)*((k:ℝ)*forestL2 H w (fun x=>r x-1)) := by
  have hs : ∀ x ∈ H,∑ _i ∈ range k,|r x-1|≤T := by
    intro x hx
    simpa only [sum_const,card_range,nsmul_eq_mul] using hsize x hx
  have H := forest_product_l2 H w (range k) (fun _ x=>r x-1) T hT hw hs
  simpa only [add_sub_cancel,prod_const,card_range,sum_const,nsmul_eq_mul] using H

/-- k identical degree factors: first variation is k times the linear
stationary bias. Product interactions cost only the squared weighted norm. -/
theorem forest_degree_power_mean (H : Finset X) (w r : X→ℝ) (k : ℕ) (T : ℝ)
    (hw : ∀ x ∈ H,0≤w x) (hw1 : ∑ x ∈ H,w x=1)
    (hsize : ∀ x ∈ H,(k:ℝ)*|r x-1|≤T) :
    |forestExpect H w (fun x=>r x^k)-1-(k:ℝ)*forestExpect H w (fun x=>r x-1)| ≤
      Real.exp T*((k:ℝ)*forestL2 H w (fun x=>r x-1))^2 := by
  have hs : ∀ x ∈ H,∑ _i ∈ range k,|r x-1|≤T := by
    intro x hx
    simpa only [sum_const,card_range,nsmul_eq_mul] using hsize x hx
  have hh := forest_product_mean (range k) H w (fun _ x=>r x-1) T hw hw1 hs
  have hOne : ∀ x,1+(r x-1)=r x := by intro x; ring
  have hLift : (∑ x ∈ H,w x*((k:ℝ)*(r x-1))) =
      (k:ℝ)*forestExpect H w (fun x=>r x-1) := by
    unfold forestExpect
    rw [mul_sum]
    exact sum_congr rfl (fun x hx=>by ring)
  simpa only [hOne,prod_const,card_range,sum_const,nsmul_eq_mul,hLift,forestExpect,forestL2] using hh

end
end JSP960.CriticalQuery.FixedSample
