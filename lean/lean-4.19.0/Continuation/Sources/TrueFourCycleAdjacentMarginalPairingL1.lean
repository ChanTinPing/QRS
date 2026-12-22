module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleAdjacentFreeEndpointCharge
@[expose] public section

/-! Finite two-coordinate passive marginal replacement. The two oriented
restricted rows can be bounded using the positive word, while the
four-cycle sum itself remains signed. There is no square of the true
marginal approximation error. -/
namespace JSP960.TrueFourCycle
open scoped BigOperators
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem open_wedge_passive_marginal_l1
    {V : Type*} [Fintype V]
    (keep : V→V→V→V→Prop) (K : V→V→V→ℝ) (L m M : V→V→ℝ)
    (b B₁ B₂ : ℝ)
    (hL : ∀ x y,|L x y-b|≤M x y) (hm : ∀ x y,|m x y-b|≤M x y)
    (h₁ : ∀ c d,(∑ v,∑ a,if keep v a c d then |K v a c| * M d a else 0)≤B₁)
    (h₂ : ∀ d a,(∑ v,∑ c,if keep v a c d then |K v a c| * M c d else 0)≤B₂) :
    (∑ v,∑ a,∑ c,∑ d, if keep v a c d then
      |K v a c*((L c d-b)*(L d a-b)-(m c d-b)*(m d a-b))| else 0)
      ≤ (B₁+B₂)*(∑ c,∑ d,|L c d-m c d|) := by
  classical
  let Δ (x y : V) := |L x y-m x y|
  let F (v a c d : V) := if keep v a c d then |K v a c| * M d a else 0
  let G (v a c d : V) := if keep v a c d then |K v a c| * M c d else 0
  have hp (v a c d : V) :
      (if keep v a c d then
        |K v a c*((L c d-b)*(L d a-b)-(m c d-b)*(m d a-b))| else 0)≤
        F v a c d*Δ c d+G v a c d*Δ d a := by
    by_cases hk : keep v a c d
    · rw [ite_eq_left hk,abs_mul,
        show (L c d-b)*(L d a-b)-(m c d-b)*(m d a-b)=
          (L c d-m c d)*(L d a-b)+(m c d-b)*(L d a-m d a) by ring]
      have h := abs_add_le ((L c d-m c d)*(L d a-b)) ((m c d-b)*(L d a-m d a))
      simp only [abs_mul] at h
      apply (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans
      have hfirst := mul_le_mul_of_nonneg_left (hL d a) (abs_nonneg (L c d-m c d))
      have hsecond := mul_le_mul_of_nonneg_right (hm c d) (abs_nonneg (L d a-m d a))
      refine (mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (abs_nonneg _)).trans_eq ?_
      simp only [F,G,Δ,ite_eq_left hk]
      ring
    · simp [hk,F,G]
  let T₁ := ∑ v,∑ a,∑ c,∑ d,F v a c d*Δ c d
  let T₂ := ∑ v,∑ a,∑ c,∑ d,G v a c d*Δ d a
  have hT₁ : T₁≤B₁*(∑ c,∑ d,Δ c d) := by
    calc
      T₁ = ∑ v,∑ c,∑ d,∑ a,F v a c d*Δ c d := by
        unfold T₁
        refine Finset.sum_congr rfl (fun v _=>?_ )
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun c _=>Finset.sum_comm)
      _ = ∑ c,∑ d,∑ v,∑ a,F v a c d*Δ c d := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun c _=>Finset.sum_comm)
      _ ≤ ∑ c,∑ d,B₁*Δ c d := by
        refine Finset.sum_le_sum (fun c _=>Finset.sum_le_sum (fun d _=>?_ ))
        simp_rw [←Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (h₁ c d) (abs_nonneg _)
      _ = _ := by simp_rw [Finset.mul_sum]
  have hT₂ : T₂≤B₂*(∑ c,∑ d,Δ c d) := by
    calc
      T₂ = ∑ v,∑ a,∑ d,∑ c,G v a c d*Δ d a := by
        unfold T₂
        exact Finset.sum_congr rfl (fun v _=>Finset.sum_congr rfl (fun a _=>Finset.sum_comm))
      _ = ∑ a,∑ d,∑ v,∑ c,G v a c d*Δ d a := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun a _=>Finset.sum_comm)
      _ ≤ ∑ a,∑ d,B₂*Δ d a := by
        refine Finset.sum_le_sum (fun a _=>Finset.sum_le_sum (fun d _=>?_ ))
        simp_rw [←Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (h₂ d a) (abs_nonneg _)
      _ = _ := by rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
  have hAny : (∑ v,∑ a,∑ c,∑ d, if keep v a c d then
      |K v a c*((L c d-b)*(L d a-b)-(m c d-b)*(m d a-b))| else 0)≤T₁+T₂ := by
    unfold T₁ T₂
    simp_rw [←Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun v _=>Finset.sum_le_sum (fun a _=>
      Finset.sum_le_sum (fun c _=>Finset.sum_le_sum (fun d _=>hp v a c d))))
  exact hAny.trans ((add_le_add hT₁ hT₂).trans_eq (by rw [add_mul]))

end
end JSP960.TrueFourCycle
