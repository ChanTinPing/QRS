module

public import CriticalQueryTrueResidualForestBranchLevels
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section
variable {X I : Type*}

/-- The positive height induction makes the short nonlinear defects available
all the way down the cutoff, while the distant messages use signed mixing.
The argument does not assume the sought sup bound at the tested root. -/
theorem forest_branch_sup_bootstrap (H : Finset X) (Q : X→X→ℝ) (w : X→ℝ)
    (child : I→Finset I) (m e : I→X→ℝ) (height : I→ℕ) (b k : ℕ)
    (B δ L E U : ℝ) (hB : 0≤B) (hδ : 0≤δ) (hE : 0≤E) (hU : 0≤U)
    (hw : ∀ y ∈ H,0<w y) (hw1 : ∑ y ∈ H,w y=1)
    (hrow : ∀ x ∈ H,forestRowAbs H Q x≤B)
    (hLeverage : ∀ x ∈ H, ∑ y ∈ H,Q x y^2/w y ≤ L)
    (hL2 : ∀ f : X→ℝ, (∑ x ∈ H,w x*(forestKernelApply H Q f x)^2) ≤
      δ*(∑ x ∈ H,w x*(f x)^2))
    (hheight : ∀ v u,u ∈ child v → height u<height v)
    (hb : ∀ v,(child v).card≤b)
    (hrec : ∀ v x,m v x=e v x+forestKernelApply H Q (fun y=>∑ u ∈ child v,m u y) x)
    (hdefect : ∀ v,(∀ u ∈ child v,∀ y ∈ H,|m u y|≤U) → ∀ y ∈ H,|e v y|≤E)
    (hbudget : (∑ j ∈ range (k+1),B^j*((b:ℝ)^j*E)) +
       Real.sqrt L * Real.sqrt (δ^k * ((b:ℝ)^(k+1)*U)^2) ≤ U) :
    ∀ v x,x ∈ H → |m v x|≤U := by
  suffices Hgood : ∀ n : ℕ,∀ v : I,height v=n → ∀ x ∈ H,|m v x|≤U by
    exact fun v x hx=>Hgood (height v) v rfl x hx
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hv x hx
    let g := fun j=>forestBranchLevel child m j v
    let d := fun j=>forestBranchLevel child e j v
    have he : ∀ u,height u≤height v → ∀ y ∈ H,|e u y|≤E := by
      intro u hu
      apply hdefect
      intro a ha
      exact ih (height a) ((hheight u a ha).trans_le (hu.trans_eq hv)) a rfl
    have hd : ∀ j,∀ x ∈ H,|d j x|≤(b:ℝ)^j*E := fun j y hy=>
      forest_branch_level_abs child e height b E hE hheight hb v y j (fun u hu=>he u hu y hy)
    have hg : ∀ y ∈ H,|g (k+1) y|≤(b:ℝ)^(k+1)*U := by
      intro y hy
      change |∑ u ∈ child v,forestBranchLevel child m k u y|≤_
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ u ∈ child v,(b:ℝ)^k*U := by
          apply sum_le_sum
          intro u hu
          apply forest_branch_level_abs child m height b U hU hheight hb u y k
          intro a ha
          exact ih (height a) ((ha.trans_lt (hheight v u hu)).trans_eq hv) a rfl y hy
        _ = ((child v).card:ℝ)*((b:ℝ)^k*U) := by simp
        _ ≤ (b:ℝ)*((b:ℝ)^k*U) := mul_le_mul_of_nonneg_right (by exact_mod_cast hb v) (by positivity)
        _ = _ := by rw [pow_succ']; ring
    have h2 : (∑ y ∈ H,w y*(g (k+1) y)^2)≤((b:ℝ)^(k+1)*U)^2 := by
      calc
        _ ≤ ∑ y ∈ H,w y*((b:ℝ)^(k+1)*U)^2 := by
          apply sum_le_sum
          intro y hy
          refine mul_le_mul_of_nonneg_left ?_ (hw y hy).le
          rw [←sq_abs (g (k+1) y)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hg y hy) 2
        _ = _ := by rw [←sum_mul,hw1,one_mul]
    have HH := forest_message_depth_mixing_bound H Q w g d (fun j=>(b:ℝ)^j*E) B δ hB hδ hw hrow hL2
      (fun j y=>forest_branch_levels_recurrence H Q child m e hrec j v y) k
      (fun j hj=>by positivity) (fun j hj=>hd j) x hx
    change |m v x| ≤ _
    refine HH.trans ((add_le_add_right ?_ _).trans hbudget)
    exact mul_le_mul (Real.sqrt_le_sqrt (hLeverage x hx))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h2 (pow_nonneg hδ _)))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg L)

end
end JSP960.CriticalQuery.FixedSample
