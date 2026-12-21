module

public import CriticalQueryActualSmoothMoments
@[expose] public section

/-! The delayed-mark inequality in the exact critical endpoint argument.
Recent records are not conditioned on pointwise: the price for retaining
them is integrated against their actual law. -/
namespace JSP960.CriticalQuery.Predictable
open Finset
noncomputable section
variable {Z I : Type*} [Fintype Z] [Fintype I]

def hazardMean (P : FiniteLaw Z) (a : Z→I→ℝ) : I→ℝ :=
  fun i=>∑ z,P.mass z*a z i

def hazardL1 (a b : I→ℝ) : ℝ := ∑ i,|a i-b i|

theorem hazardL1_triangle (a b c : I→ℝ) :
    hazardL1 a c≤hazardL1 a b+hazardL1 b c := by
  unfold hazardL1
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h : a i-c i=(a i-b i)+(b i-c i) := by ring
  rw [h]
  exact abs_add_le _ _

theorem hazardL1_symm (a b : I→ℝ) : hazardL1 a b=hazardL1 b a := by
  unfold hazardL1
  exact sum_congr rfl fun i _=>abs_sub_comm _ _

theorem hazardL1_mean_le (P : FiniteLaw Z) (a : Z→I→ℝ) (b : I→ℝ) :
    hazardL1 (hazardMean P a) b≤∑ z,P.mass z*hazardL1 (a z) b := by
  unfold hazardL1 hazardMean
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  have h : (∑ z,P.mass z*a z i)-b i = ∑ z,P.mass z*(a z i-b i) := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,P.total,one_mul]
  rw [h]
  exact (abs_sum_le_sum_abs _ _).trans_eq
    (sum_congr rfl fun z _=>by rw [abs_mul,abs_of_nonneg (P.nonneg z)])

theorem delay_mark_record_l1 [DecidableEq Z] (P : FiniteLaw Z) (z0 : Z) (a : Z→I→ℝ)
    (β : ℝ) (ha : ∀ z i,0≤a z i) (hβ : ∀ z,(∑ i,a z i)≤β) :
    (∑ z,P.mass z*hazardL1 (a z) (hazardMean P a))≤4*β*(∑ z∈univ.erase z0,P.mass z) := by
  have hAll (z : Z) : hazardL1 (a z) (a z0)≤2*β := by
    unfold hazardL1
    apply (sum_le_sum (fun i _=>abs_sub_le (a z i) 0 (a z0 i))).trans
    simp only [sub_zero,zero_sub,abs_neg,sum_add_distrib,abs_of_nonneg (ha _ _)]
    linarith only [hβ z,hβ z0]
  have hRare :
      (∑ z,P.mass z*hazardL1 (a z) (a z0))≤2*β*(∑ z∈univ.erase z0,P.mass z) := by
    have h0 : P.mass z0*hazardL1 (a z0) (a z0)=0 := by simp [hazardL1]
    rw [←sum_erase_add _ _ (mem_univ z0),h0,add_zero,mul_comm (2*β),sum_mul]
    exact sum_le_sum (fun z _=>mul_le_mul_of_nonneg_left (hAll z) (P.nonneg z))
  have hOne :
      hazardL1 (a z0) (hazardMean P a)≤(∑ z,P.mass z*hazardL1 (a z) (a z0)) := by
    rw [hazardL1_symm]
    exact hazardL1_mean_le P a (a z0)
  have hTri :
      (∑ z,P.mass z*hazardL1 (a z) (hazardMean P a))≤
        ∑ z,P.mass z*(hazardL1 (a z) (a z0)+hazardL1 (a z0) (hazardMean P a)) :=
    sum_le_sum fun z _=>mul_le_mul_of_nonneg_left
      (hazardL1_triangle (a z) (a z0) (hazardMean P a)) (P.nonneg z)
  simp only [mul_add,sum_add_distrib,←sum_mul,P.total,one_mul] at hTri
  linarith only [hTri,hOne,hRare]

theorem delay_mark_cells_l1 [DecidableEq Z] {H : Type*} [Fintype H]
    (L : FiniteLaw H) (P : H→FiniteLaw Z) (z0 : Z) (a : H→Z→I→ℝ)
    (β : ℝ) (ha : ∀ h z i,0≤a h z i) (hβ : ∀ h z,(∑ i,a h z i)≤β) :
    (∑ h,L.mass h*(∑ z,(P h).mass z*hazardL1 (a h z) (hazardMean (P h) (a h)))) ≤
      4*β*(∑ h,L.mass h*(∑ z∈univ.erase z0,(P h).mass z)) := by
  apply (sum_le_sum (fun h _=>mul_le_mul_of_nonneg_left
    (delay_mark_record_l1 (P h) z0 (a h) β (ha h) (hβ h)) (L.nonneg h))).trans_eq
  rw [mul_sum]
  apply sum_congr rfl
  intro h _
  ring

#print axioms delay_mark_cells_l1
end
end JSP960.CriticalQuery.Predictable
