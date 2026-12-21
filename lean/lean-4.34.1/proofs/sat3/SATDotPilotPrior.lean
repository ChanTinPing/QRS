module

public import SATDotPilotBand
public import SATDotPilotCheck
public import SATDotRayPilotTail
@[expose] public section
noncomputable section
namespace Response.SATModel.Field.Mesh.Ray.Pilot
open Finset Pack
open ER (Law)

theorem head {P : Law} (hp : P ∈ Box) (n : ℕ) (hn : n ≤ 1593) :
    10^40 * (∑ i ∈ range n,(moment P (i+1)^2 - hit trial (i+1))^2) ≤ (bill n:ℝ) ∧
    (sav n:ℝ) ≤ 10^10 * ∑ i ∈ range n,moment P (i+1) ∧
    10^20 * (∑ i ∈ range n,moment P (i+1)^2) ≤ (sqs n:ℝ) := by
  induction n with
  | zero => simp [bill,sav,sqs]
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih (by omega)
    obtain ⟨hl,hu⟩ := cell_bound hp (n+1)
    have hx := pow_le_pow_left₀ (mul_nonneg (by norm_num) (abs_nonneg _))
      (gap_bound (n+1) (by omega) hp) 2
    rw [mul_pow,sq_abs,←pow_mul] at hx
    have hy := pow_le_pow_left₀ (mul_nonneg (by norm_num) (moment_mem _ _).1) hu 2
    rw [mul_pow,←pow_mul] at hy
    rw [sum_range_succ,sum_range_succ,sum_range_succ,bill,sav,sqs]
    simp only [Nat.cast_add, Nat.cast_pow, mul_add]
    exact ⟨add_le_add a hx,add_le_add b hl,add_le_add c hy⟩

set_option maxHeartbeats 1500000

theorem long_tail {P : Law} (hp : P ∈ Box)
    (hb : 10^40 * (∑ i ∈ range 1593,(moment P (i+1)^2 - hit trial (i+1))^2) ≤ 806*10^25)
    (hl : 3142*10^7 ≤ 10^10 * ∑ i ∈ range 1593,moment P (i+1))
    (hu : 10^20 * (∑ i ∈ range 1593,moment P (i+1)^2) ≤ 384*10^17)
    (n : ℕ) :
    (∑ i ∈ range (1593+n),(moment P (i+1)^2 - hit trial (i+1))^2) ≤ (0.000000982:ℝ)^2 ∧
    (∑ i ∈ range (1593+n),moment P (i+1)^2) ≤ (0.41:ℝ) := by
  have htail : ∑ i ∈ range n,moment P (1594+i) ≤ 0.858 := by
    have h := power_budget.mpr hp.2 (1594+n)
    rw [sum_range_add, show 1594 = (1593:ℕ)+1 from rfl] at h
    rw [sum_range_succ', moment_zero] at h
    linarith only [h,hl]
  have hpeak : moment P 1593 ≤ 0.000056 := by
    have h := (endpoints hp (r := (1593,521564,559642)) (by decide +kernel)).2
    norm_num at h
    linarith only [h]
  have hpoint (i : ℕ) : (moment P (1594+i)^2-hit trial (1594+i))^2 ≤
      0.000056 ^ 3 * moment P (1594+i) + hit trial (1594+i)^2 ∧
      moment P (1594+i)^2 ≤ 0.000056 * moment P (1594+i) := by
    have h₀ := (moment_mem P (1594+i)).1
    have h₁ := (hit_mem trial (1594+i)).1
    have h₂ := (moment_down P (show 1593 ≤ 1594+i by omega)).trans hpeak
    have hp₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ h₂ 3) h₀
    refine ⟨?_, by rw [sq];exact mul_le_mul_of_nonneg_right h₂ h₀⟩
    linarith only [hp₃, mul_nonneg (sq_nonneg (moment P (1594+i))) h₁]
  have hcost := sum_le_sum (s := range n) (fun i _ => (hpoint i).1)
  have hsqs := sum_le_sum (s := range n) (fun i _ => (hpoint i).2)
  rw [sum_add_distrib, ← mul_sum] at hcost
  rw [← mul_sum] at hsqs
  simp only [sum_range_add, show ∀ i : ℕ, 1593+i+1 = 1594+i by omega]
  exact ⟨by linarith only [hb,hcost,htail,pilot_hit_tail n], by linarith only [hu,hsqs,htail]⟩

theorem all_orders {P : Law} (hp : P ∈ Box) (n : ℕ) :
    (∑ i ∈ range n,(moment P (i+1)^2-hit trial (i+1))^2) ≤ (0.000000982:ℝ)^2 ∧
    (∑ i ∈ range n,moment P (i+1)^2) ≤ (0.41:ℝ) := by
  obtain ⟨b,s,q⟩ := head hp 1593 le_rfl
  have hb : (bill 1593:ℝ) ≤ 806*10^25 := by exact_mod_cast checked.1
  have hs : (3142:ℝ)*10^7 ≤ sav 1593 := by exact_mod_cast checked.2.1
  have hq : (sqs 1593:ℝ) ≤ 384*10^17 := by exact_mod_cast checked.2.2
  obtain ⟨h,k⟩ := long_tail hp (b.trans hb) (hs.trans s) (q.trans hq) n
  have hh := range_mono (show n ≤ 1593+n by omega)
  exact ⟨le_trans (sum_le_sum_of_subset_of_nonneg hh (fun i _ _ => sq_nonneg _)) h,
         le_trans (sum_le_sum_of_subset_of_nonneg hh (fun i _ _ => sq_nonneg _)) k⟩

end Response.SATModel.Field.Mesh.Ray.Pilot

namespace Response.SATModel.Field.Mesh.Ray
open Finset Pack

theorem pilot_error (n : ℕ) :
    ∑ i ∈ range n,(moment Boundary.prior (i+1)^2-hit trial (i+1))^2 ≤
      (0.000000982:ℝ)^2 := (Pilot.all_orders Boundary.in_box n).1

theorem pilot_budget (n : ℕ) :
    ∑ i ∈ range n,moment Boundary.prior (i+1)^2 ≤ (0.41:ℝ) :=
  (Pilot.all_orders Boundary.in_box n).2

#print axioms pilot_error
#print axioms pilot_budget
end Response.SATModel.Field.Mesh.Ray

