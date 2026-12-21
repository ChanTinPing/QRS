module

public import Response.SAT.Resid
public import Response.Observation.Series
@[expose] public section
open Real Set
noncomputable section
namespace Response.SAT.Shape
open Observation

def part (p : ℝ) := (1-p)*log (1-p)/p
def total (p : ℝ) := 1.51*part p-3.51*part (p^2)+3.17*part (p^3)-part (p^4)
def gain (x : ℝ) := x^3*(0.83-x)

theorem gen {p : ℝ} (hp : p ∈ Ioc (0:ℝ) 1) :
    HasSum (fun n : ℕ => coeff n * p^(n+1)) (part p + 1) := by
  have h := hp.1
  convert (log_series (Ioc_subset_Icc_self hp)).div_const p using 1
  · funext n
    rw [show n+2=n+1+1 by omega, pow_succ]
    field_simp
    ring
  unfold part logCost
  field_simp

theorem series {p : ℝ} (hp : p ∈ Ioc (0:ℝ) 1) :
    HasSum (fun n : ℕ => coeff n * gain (1-p^(n+1))) (total p) := by
  have h (i : ℕ) := gen (p := p^i) ⟨pow_pos hp.1 _,pow_le_one₀ hp.1.le hp.2⟩
  have ht := gen (p := 1) ⟨by norm_num,le_rfl⟩
  convert (((((ht.mul_left (-0.17)).add ((gen hp).mul_left 1.51)).sub
    ((h 2).mul_left 3.51)).add ((h 3).mul_left 3.17)).sub (h 4)) using 1
  · funext n
    simp only [one_pow,← pow_mul, Nat.mul_comm 2 (n+1),Nat.mul_comm 3 (n+1),
      Nat.mul_comm 4 (n+1)]
    simp only [pow_mul]
    unfold gain
    ring
  rw [show part 1 = 0 by norm_num [part]]
  unfold total
  ring

set_option maxHeartbeats 1000000 in
theorem total_nonneg {p : ℝ} (hp : p ∈ Ico (0.77:ℝ) 1) :
    0 ≤ total p := by
  have hx : 0 < p := by linarith [hp.1]
  have hy : 0 < 1-p := sub_pos.mpr hp.2
  obtain ⟨h₁,h₂,h₃,h₄⟩ := terms hp
  have h := envelope_nonneg (Ico_subset_Icc_self hp)
  have he : 0 ≤ (1-p)^2*(1-0.17*p)*(-log (1-p)) -
      3.51*p^2*(1+p)*log (1+p) + 3.17*p*(1+p+p^2)*log (1+p+p^2) -
      (1+p)*(1+p^2)*log ((1+p)*(1+p^2)) := by
    refine h.trans (sub_le_sub (add_le_add (sub_le_sub ?_ ?_) ?_) ?_)
    · exact mul_le_mul_of_nonneg_left h₁ (mul_nonneg (sq_nonneg _) (by linarith [hp.2]))
    · exact mul_le_mul_of_nonneg_left h₂ (by positivity)
    · exact mul_le_mul_of_nonneg_left h₃ (by positivity)
    exact mul_le_mul_of_nonneg_left h₄ (by positivity)
  have ht : p^4*total p = (1-p)*((1-p)^2*(1-0.17*p)*(-log (1-p)) -
      3.51*p^2*(1+p)*log (1+p) + 3.17*p*(1+p+p^2)*log (1+p+p^2) -
      (1+p)*(1+p^2)*log ((1+p)*(1+p^2))) := by
    unfold total part
    rw [show 1-p^4 = (1-p)*((1+p)*(1+p^2)) by ring,
      show 1-p^3 = (1-p)*(1+p+p^2) by ring, show 1-p^2 = (1-p)*(1+p) by ring,
      log_mul hy.ne' (by positivity), log_mul hy.ne' (by positivity), log_mul hy.ne' (by positivity)]
    field_simp
    ring
  exact nonneg_of_mul_nonneg_right (ht.symm ▸ mul_nonneg hy.le he : 0 ≤ p^4*total p)
    (by positivity)
end Response.SAT.Shape
