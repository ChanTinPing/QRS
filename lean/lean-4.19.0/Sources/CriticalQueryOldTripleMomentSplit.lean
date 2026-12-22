module

public import CriticalQueryAdaptiveFactorial
public import CriticalQueryFrozenNeighbors
public import Mathlib.Data.Nat.Choose.Bounds
@[expose] public section

/-!
# Split the one owning-child batch from the old-neighbor arrival count
The exceptional constant is paid only for vertices which genuinely own
a processed batch, never for all n host labels. This yields the old–old
overlap's cubic factorial expectation at the required rate.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
noncomputable section

theorem third_plain_moment_bound (m : ℕ) :
    (m:ℝ)^3≤36*(m.choose 3:ℝ)+8 := by
  by_cases hm : 3≤m
  · have hma : (3:ℝ)≤m := by exact_mod_cast hm
    have hN1 : 1≤m := by omega
    have hN2 : 2≤m := by omega
    have hprodN : m*(m-1)*(m-2)=6*m.choose 3 := by
      have hh := Nat.descFactorial_eq_factorial_mul_choose m 3
      simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,
        Nat.factorial_succ,Nat.factorial_zero] at hh
      nlinarith
    have hprod : (m:ℝ)*((m:ℝ)-1)*((m:ℝ)-2)=6*(m.choose 3:ℝ) := by
      have h := congrArg (fun x : ℕ => (x:ℝ)) hprodN
      push_cast [Nat.cast_sub hN1,Nat.cast_sub hN2] at h
      exact h
    have h1 : (m:ℝ)/2≤(m:ℝ)-1 := by linarith
    have h2 : (m:ℝ)/3≤(m:ℝ)-2 := by linarith
    have hle := mul_le_mul h1 h2 (by positivity : 0≤(m:ℝ)/3)
      (by linarith : 0≤(m:ℝ)-1)
    have hle' := mul_le_mul_of_nonneg_left hle (show 0≤(m:ℝ) by positivity)
    nlinarith
  · have hm2 : (m:ℝ)≤2 := by exact_mod_cast (show m≤2 by omega)
    have h3 := pow_le_pow_left₀ (show 0≤(m:ℝ) by positivity) hm2 3
    nlinarith [show 0≤(m.choose 3:ℝ) by positivity]

theorem split_own_third_coefficient (a b : ℕ) :
    ((a+b).choose 3:ℝ)≤24*((a.choose 3:ℝ)+(b.choose 3:ℝ)+1) := by
  have h := Nat.choose_le_pow_div (α := ℝ) 3 (a+b)
  norm_num [Nat.factorial_succ] at h
  have hpoly : ((a:ℝ)+(b:ℝ))^3≤4*((a:ℝ)^3+(b:ℝ)^3) := by
    nlinarith [mul_nonneg (sq_nonneg ((a:ℝ)-b)) (show 0≤(a:ℝ)+b by positivity)]
  nlinarith [third_plain_moment_bound a,third_plain_moment_bound b]

/-- The global cubic charge is a sum of before-own arrivals everywhere
and an exceptional term only at the actually processed vertices. -/
theorem summed_third_own_budget {V : Type*} [DecidableEq V] (P D : Finset V)
    (hD : D⊆P) (cnt before own : V→ℕ)
    (h0 : ∀ w∈P\D,cnt w≤before w)
    (h1 : ∀ w∈D,cnt w≤before w+own w) :
    (∑ w∈P, ((cnt w).choose 3:ℝ))≤
      24*((∑ w∈P, ((before w).choose 3:ℝ))+
        (∑ w∈D, ((own w).choose 3:ℝ))+(D.card:ℝ)) := by
  have hL (w : V) (hw : w∈P) : ((cnt w).choose 3:ℝ)≤
      24*((before w).choose 3:ℝ)+if w∈D then 24*((own w).choose 3:ℝ)+24 else 0 := by
    by_cases h : w∈D
    · rw [ite_eq_left h]
      have hh := split_own_third_coefficient (before w) (own w)
      have hM : ((cnt w).choose 3:ℝ)≤((before w+own w).choose 3:ℝ) := by
        exact_mod_cast Nat.choose_le_choose 3 (h1 w h)
      linarith
    · rw [ite_eq_right h,add_zero]
      have hM : ((cnt w).choose 3:ℝ)≤((before w).choose 3:ℝ) := by
        exact_mod_cast Nat.choose_le_choose 3 (h0 w (mem_sdiff.mpr ⟨hw,h⟩))
      linarith [show 0≤((before w).choose 3:ℝ) by positivity]
  apply (sum_le_sum hL).trans_eq
  rw [sum_add_distrib,← mul_sum,← sum_filter]
  have he : P.filter (fun w => w∈D)=D := by ext w; simp [and_iff_right_of_imp (fun h => hD h)]
  rw [he,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  ring

/-- Only the truly squared rate error is estimated here; this is not the
linear compensator in the active-bin Cox/Poisson process. -/
theorem scaled_old_triple_square (R B A C D E H : ℝ) (hR : 0<R)
    (hB : 0≤B) (hC : 0≤C)
    (hH : H≤D*B^3*R^3+E*R^2) :
    (A/R^3)^2*(C*R^2*B)*H≤A^2*C*D*(B^4/R)+A^2*C*E*(B/R^2) := by
  apply (mul_le_mul_of_nonneg_left hH (by positivity)).trans_eq
  field_simp [hR.ne']


#print axioms third_plain_moment_bound
#print axioms summed_third_own_budget
#print axioms scaled_old_triple_square
end
end JSP960.CriticalQuery.FixedSample
