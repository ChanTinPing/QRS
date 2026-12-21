module

public import Response.Regular.FineBalance
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {C : Type*} [Fintype C] [DecidableEq C] {k : ℝ}

theorem retained_margin (hk : 0 < k) (v : Option C)
    {r g : Option C → ℝ} (nr : ∀ j, 0 ≤ r j) (ng : ∀ j, 0 ≤ g j)
    (margin : (1-1/10^20)/k ≤ ∑ j, r j)
    (cap : ∀ j ∈ hardSet C, r j ≤ (1/10^21)/k)
    (keep : ∀ j ∈ alternatives v, (1-1/10^17)*r j ≤ g j) :
    (1-1/10^16)/k - r none ≤ ∑ j, g j := by
  have z (j : Option C) : (1-1/10^17)*r j ≤ g j +
      (if j = none then r j else 0) + (if j = v then (1/10^21)/k else 0) := by
    by_cases n : j = none
    · rw [ite_eq_left n]
      split <;> linarith only [ng j,nr j,show 0 ≤ (1/10^21)/k by positivity]
    have jh : j ∈ hardSet C := by cases j with
      | none => exact (n rfl).elim
      | some i => exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    rw [ite_eq_right n,add_zero]
    split
    next => linarith only [ng j,nr j,cap j jh]
    next h => rw [add_zero]; exact keep j (Finset.mem_erase.mpr ⟨h,jh⟩)
  have e := Finset.sum_le_sum (s:=Finset.univ) fun j _ => z j
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,↓reduceIte] at e
  rw [div_le_iff₀ hk] at margin
  rw [sub_le_iff_le_add,div_le_iff₀ hk]
  have h := mul_le_mul_of_nonneg_right e hk.le
  rw [add_mul,div_mul_cancel₀ _ hk.ne'] at h
  linarith only [h,margin]

def MixedProfile (a : Labels C) (g r : Labels C → ℝ) (k : ℝ) :=
  (∀ i ∈ alternatives a.1, (1-1/10^16)/k - r (i,none) ≤ marginal Prod.fst g i) ∧
  (∀ j ∈ alternatives a.2, (1-1/10^16)/k - r (none,j) ≤ marginal Prod.snd g j) ∧
  ∀ i ∈ alternatives a.1, ∀ j ∈ alternatives a.2, g (i,j) ≤ softH k

end Response.Regular
