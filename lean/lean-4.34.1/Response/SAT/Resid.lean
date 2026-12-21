module

public import Response.SAT.Log
@[expose] public section
open Real Set
noncomputable section
namespace Response.SAT.Shape

def envelope (p : ℝ) :=
  let u := 1-p
  u^2*(1-0.17*p)*(1.38629+(1-4*u)) -
    3.51*p^2*(1+p)*(0.69315-poly (u/2)) +
    3.17*p*(1+p+p^2)*(1.09861-lower (u-u^2/3)) -
    (1+p)*(1+p^2)*(1.38630-poly (u/2)-poly (u-u^2/2))

set_option maxHeartbeats 4000000 in
theorem envelope_nonneg {p : ℝ} (hp : p ∈ Icc (0.77:ℝ) 1) :
    0 ≤ envelope p := by
  let x := p-0.77
  let y := 1-p
  have hx : 0 ≤ x := sub_nonneg.mpr hp.1
  have hy : 0 ≤ y := sub_nonneg.mpr hp.2
  have he : envelope p =
      (32769594995864516442796767181/36450000000000000000000000000000)*x^0 +
      (49149893452116276027055741/4556250000000000000000000000)*x^1 +
      (124852651836913043220284611/1215000000000000000000000000)*x^1*y +
      (99632303946275490195156419/36450000000000000000000000)*x^3 +
      (108884434327249393679723/182250000000000000000000)*x^3*y +
      (123608651769867861611/303750000000000000000)*x^4*y +
      (5871919978733095331/6075000000000000000)*x^5*y +
      (11814601493119247/60750000000000000)*x^7 +
      (322126863480331/135000000000000)*x^8 +
      (19540960154759/7290000000000)*x^9 +
      (501909452459/364500000000)*x^10 +
      (462250547/1215000000)*x^11 +
      (507517/9112500)*x^12 +
      (317/91125)*x^13 := by
    unfold envelope lower poly x y
    ring
  rw [he]
  positivity

theorem terms {p : ℝ} (hp : p ∈ Ico (0.77:ℝ) 1) :
    1.38629+(1-4*(1-p)) ≤ -log (1-p) ∧
    log (1+p) ≤ 0.69315-poly ((1-p)/2) ∧
    1.09861-lower ((1-p)-(1-p)^2/3) ≤ log (1+p+p^2) ∧
    log ((1+p)*(1+p^2)) ≤ 1.38630-poly ((1-p)/2)-poly ((1-p)-(1-p)^2/2) := by
  have hl := hp.1
  have hu := hp.2
  have h : 0 < 1-p := sub_pos.mpr hu
  have hx : 0 ≤ p := by linarith
  have h₂ := (log_bounds (x := (1-p)/2) ⟨by linarith,by linarith⟩).2
  have h₃ := (log_bounds (x := (1-p)-(1-p)^2/3) ⟨by nlinarith,by nlinarith⟩).1
  have h₄ := (log_bounds (x := (1-p)-(1-p)^2/2) ⟨by nlinarith,by nlinarith⟩).2
  have he : log (1+p) = log 2 + log (1-(1-p)/2) := by
    rw [← log_mul (by norm_num) (by linarith)]
    congr 1; ring
  have hf : log (1+p+p^2) = log 3 + log (1-((1-p)-(1-p)^2/3)) := by
    rw [← log_mul (by norm_num) (by nlinarith)]
    congr 1; ring
  have hg : log (1+p^2) = log 2 + log (1-((1-p)-(1-p)^2/2)) := by
    rw [← log_mul (by norm_num) (by nlinarith)]
    congr 1; ring
  have hh := log_le_sub_one_of_pos (show 0 < 2*(2*(1-p)) by positivity)
  rw [log_mul (by norm_num) (by positivity),log_mul (by norm_num) h.ne'] at hh
  rw [log_mul (by positivity : 1+p ≠ 0) (by positivity : 1+p^2 ≠ 0)]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [log_two_gt_d9,hh]
  · linarith only [he,h₂,log_two_lt_d9]
  · linarith only [hf,h₃,log_three_gt_d9]
  linarith only [he,hg,h₂,h₄,log_two_lt_d9]
end Response.SAT.Shape
