module

public import Response.Regular.DiscountedSite
@[expose] public section

noncomputable section
namespace Response.Regular
variable {A B D : Type*} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] [Fintype D]

theorem charged_fiber (c : D → Finset A × Finset B) (w : D → ℝ) {M : ℝ} (hm : 1 ≤ M) :
    (∑ t, |fiber c w t| / M^(pinArity t)) ≤
      |fiber c w (∅,∅)| + (∑ b, if c b = (∅,∅) then 0 else |w b|) / M := by
  have p : 0 < M := by linarith
  let q := fun t : Finset A × Finset B => if t = (∅,∅) then (0:ℝ) else 1/M
  have e : (∑ b, if c b = (∅,∅) then 0 else |w b|) / M =
      ∑ t, fiber c (fun b => |w b|) t * q t := by
    rw [← integrate_fiber,div_eq_mul_inv,Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by unfold q; split <;> simp
  have m : |fiber c w (∅,∅)| = ∑ t : Finset A × Finset B, if t = (∅,∅) then |fiber c w (∅,∅)| else 0 := by simp
  rw [e,m,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => ?_
  by_cases h : t = (∅,∅)
  · simp [h,q,pinArity]
  have u : 1 ≤ pinArity t := by
    unfold pinArity
    by_contra! r
    exact h (Prod.ext (Finset.card_eq_zero.mp (by omega)) (Finset.card_eq_zero.mp (by omega)))
  have b : |fiber c w t| ≤ fiber c (fun b => |w b|) t := by
    unfold fiber
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    exact Finset.sum_congr rfl fun i _ => by split <;> simp
  simp only [q,h,↓reduceIte,zero_add,← mul_div_assoc,mul_one]
  exact div_le_div₀ ((abs_nonneg _).trans b) b p (le_self_pow₀ hm (by omega))

omit [Fintype A] [Fintype B] [Fintype D] in
theorem stamp_blank (π : D → A) (σ : D → B) (I : Finset A) (J : Finset B)
    (b : D) : slotStamp π σ I J b = (∅,∅) ↔ π b ∉ I ∧ σ b ∉ J := by
  by_cases u : π b ∈ I <;> by_cases v : σ b ∈ J <;> simp [slotStamp,stamp,u,v]

theorem unmarked_charge (π : D → A) (σ : D → B) (I : Finset A) (J : Finset B)
    (f : D → Bool → Bool → ℝ) {M : ℝ} (hm : 1 ≤ M) :
    chargedSite π σ I J f M ≤
      |∑ b, if π b ∈ I ∨ σ b ∈ J then 0 else f b false false| +
      (∑ b, if π b ∈ I ∨ σ b ∈ J then |stampMass π σ I J f b| else 0) / M := by
  refine (charged_fiber (slotStamp π σ I J) (stampMass π σ I J f) hm).trans_eq ?_
  congr 2
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp only [stamp_blank]
    by_cases u : π b ∈ I <;> by_cases v : σ b ∈ J <;>
      simp [stampMass,mixedDifference,pinDifference,u,v]
  · refine Finset.sum_congr rfl fun b _ => ?_
    simp [stamp_blank,← not_or]

end Response.Regular
