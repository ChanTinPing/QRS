module

public import CriticalQueryResidualConditioning
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {A B : Type*} [Fintype A] [Fintype B]

omit [Fintype B] in
theorem reference_bounded_test_tv (p q : FiniteLaw A) (ε : ℝ)
    (h : EventTVBound p.mass q.mass ε) (f : A→ℝ) (hf : ∀ a,0≤f a ∧ f a≤1) :
    |mean p f-mean q f|≤ε := by
  classical
  let d (a : A) := p.mass a-q.mass a
  let P := (univ : Finset A).filter (fun a => 0≤d a)
  let M := (univ : Finset A).filter (fun a => d a<0)
  have hTop : ∑ a,d a*f a ≤ ∑ a∈P,d a := by
    rw [sum_filter]
    apply sum_le_sum
    intro a _
    split
    · rename_i hd
      simpa using mul_le_mul_of_nonneg_left (hf a).2 hd
    · rename_i hd
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hd) (hf a).1
  have hBot : ∑ a∈M,d a ≤ ∑ a,d a*f a := by
    rw [sum_filter]
    apply sum_le_sum
    intro a _
    split
    · rename_i hd
      simpa using mul_le_mul_of_nonpos_left (hf a).2 hd.le
    · rename_i hd
      exact mul_nonneg (le_of_not_gt hd) (hf a).1
  have hP : |∑ a∈P,d a|≤ε := by simpa only [d,sum_sub_distrib] using h P
  have hM : |∑ a∈M,d a|≤ε := by simpa only [d,sum_sub_distrib] using h M
  have hEq : ∑ a,d a*f a=mean p f-mean q f := by simp only [d,mean,sub_mul,sum_sub_distrib]
  rw [← hEq]
  exact abs_le.mpr ⟨(abs_le.mp hM).1.trans hBot,hTop.trans (abs_le.mp hP).2⟩

def referenceJointMass (p : FiniteLaw A) (K : A→FiniteLaw B) (ab : A×B) : ℝ :=
  p.mass ab.1*(K ab.1).mass ab.2

theorem reference_joint_kernel_tv (p q : FiniteLaw A) (K L : A→FiniteLaw B)
    (ε : ℝ) (δ : A→ℝ) (hM : EventTVBound p.mass q.mass ε)
    (hK : ∀ a,EventTVBound (K a).mass (L a).mass (δ a)) :
    EventTVBound (referenceJointMass p K) (referenceJointMass q L) (ε+mean p δ) := by
  classical
  intro S
  let t (a : A) : Finset B := univ.filter (fun b => (a,b)∈S)
  let u (a : A) := ∑ b∈t a,(K a).mass b
  let v (a : A) := ∑ b∈t a,(L a).mass b
  have hr (p' : FiniteLaw A) (K' : A→FiniteLaw B) :
      ∑ ab∈S,referenceJointMass p' K' ab=mean p' (fun a => ∑ b∈t a,(K' a).mass b) := by
    rw [show S=(univ : Finset (A×B)).filter (·∈S) by simp, sum_filter]
    rw [← univ_product_univ, sum_product]
    unfold mean
    apply sum_congr rfl
    intro a _
    dsimp [t]
    rw [sum_filter,mul_sum]
    apply sum_congr rfl
    intro b _
    by_cases h : (a,b)∈S <;> simp [h,referenceJointMass]
  rw [hr p K, hr q L]
  change |mean p u - mean q v|≤_
  have hv (a : A) : 0≤v a ∧ v a≤1 :=
    ⟨sum_nonneg (fun b _ => (L a).nonneg b),
      by rw [← (L a).total]; exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun b _ _ => (L a).nonneg b)⟩
  have hx : |mean p u-mean p v|≤mean p δ := by
    rw [show mean p u-mean p v=∑ a,p.mass a*(u a-v a) by simp only [mean,mul_sub,sum_sub_distrib]]
    refine (abs_sum_le_sum_abs _ univ).trans ?_
    unfold mean
    exact sum_le_sum (fun a _ => by
      rw [abs_mul,abs_of_nonneg (p.nonneg a)]
      exact mul_le_mul_of_nonneg_left (hK a (t a)) (p.nonneg a))
  have hy := reference_bounded_test_tv p q ε hM v hv
  rw [show mean p u-mean q v=(mean p u-mean p v)+(mean p v-mean q v) by ring]
  exact (abs_add_le _ _).trans (by linarith)

end
end JSP960.CriticalQuery.Reference
