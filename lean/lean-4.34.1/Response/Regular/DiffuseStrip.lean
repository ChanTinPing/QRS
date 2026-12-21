module

public import Response.Regular.RegularTransfer
public import Response.Regular.ReferenceProfile
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {k p q : ℝ}

def diffuseTable (r : Labels C → ℝ) (k : ℝ) : Prop :=
  (∀ i ∈ hardSet C, (1-1/10^9)/k ≤ ∑ j, r (i,j)) ∧
  (∀ j ∈ hardSet C, (1-1/10^9)/k ≤ ∑ i, r (i,j)) ∧
  (∀ i j, i ∈ hardSet C → j ∈ hardSet C → r (i,j) ≤ (1/10^12)/k)

omit [Fintype C] in
theorem compatible_kernel_floor (hp : 0 ≤ p) (hl : p < 1) (hq : 0 ≤ q)
    (a b : Option C) (ne : b ≠ a) : q ≤ kernel q p a b := by
  have h := sub_pos.mpr hl
  have e : q ≤ q/(1-p) := (le_div_iff₀ h).mpr (by nlinarith)
  have g : q ≤ q/(1-p)^2 :=
    e.trans (div_le_div_of_nonneg_left hq (by positivity) (by nlinarith))
  cases a <;> cases b <;> simp only [kernel] <;> first | exact e | exact le_rfl | skip
  rw [ite_eq_right (fun x => ne (congrArg some x.symm))]
  exact g

theorem diffuse_strip (hk : 0 < k) (hp : 0 ≤ p) (hl : p < 1) (hq : 0 ≤ q)
    (floor : 1-1/10^9 ≤ q^2)
    (u v i : Option C) (h : i ∈ alternatives u)
    (r : Option C → ℝ) (nr : ∀ j, 0 ≤ r j)
    (margin : (1-1/10^9)/k ≤ ∑ j, r j) (cap : r v ≤ (1/10^12)/k)
    {α : ℝ} (pos : 0 < α) (upper : α ≤ 1+1/10^9) :
    (1-1/10000000)/k ≤ ∑ j, kernel q p u i * kernel q p v j * r j / α := by
  have b := compatible_kernel_floor hp hl hq u i (Finset.mem_erase.mp h).1
  have g (j : Option C) :
      (1-1/10^9)*(r j - if j = v then r j else 0) ≤ kernel q p u i * kernel q p v j * r j := by
    by_cases m : j = v
    · rw [ite_eq_left m,sub_self,mul_zero]
      exact mul_nonneg (mul_nonneg (hq.trans b) (kernel_limit hq hp hl v j).1) (nr j)
    rw [ite_eq_right m,sub_zero]
    apply mul_le_mul_of_nonneg_right _ (nr j)
    rw [sq] at floor
    exact floor.trans (mul_le_mul b (compatible_kernel_floor hp hl hq v j m) hq (hq.trans b))
  have e := Finset.sum_le_sum (s := Finset.univ) fun j _ => g j
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,↓reduceIte] at e
  simp only [div_eq_mul_inv _ α,← Finset.sum_mul]
  rw [← div_eq_mul_inv _ α,le_div_iff₀ pos]
  rw [div_le_iff₀ hk] at margin
  rw [le_div_iff₀ hk] at cap
  rw [div_mul_eq_mul_div,div_le_iff₀ hk]
  linarith only [margin,cap,upper,mul_le_mul_of_nonneg_right e hk.le]

end Response.Regular
