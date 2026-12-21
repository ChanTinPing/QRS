module

public import Response.Regular.ChannelRare
public import Response.Regular.ChannelLaws
@[expose] public section

open Finset Matrix Response.Regular.Slot.Read
noncomputable section
namespace Response.Regular.Channel
variable {C : Type} [Fintype C] [DecidableEq C] {n d : ℕ} {p : ℝ}

theorem scale {k α D : ℝ} (h : 20 ≤ k) (p0 : 0 ≤ p) (p1 : k*p ≤ 1)
    (a : k*α ≤ 1) (D0 : 0 ≤ D) (D1 : k*(k-1)*(1/2-p)*D ≤ α) :
    k*D ≤ 4/k^2 := by
  have hk : 0 < k := by linarith
  have ps : p ≤ 1/20 := by nlinarith
  have e : k/4 ≤ (k-1)*(1/2-p) := by
    nlinarith only [h,mul_nonneg (show 0 ≤ k-1 by linarith) (sub_nonneg.mpr ps)]
  have t := mul_le_mul_of_nonneg_right e (mul_nonneg hk.le D0)
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left t hk.le,mul_le_mul_of_nonneg_left D1 hk.le,a]

theorem range {k α D : ℝ} (h : 20 ≤ k) (p0 : 0 ≤ p) (p1 : k*p ≤ 1)
    (a0 : 0 ≤ α) (a : k*α ≤ 1) (D0 : 0 ≤ D) (D1 : k*D ≤ 4/k^2) :
    0 ≤ (p+α*D)/(1-p) ∧ (p+α*D)/(1-p) ≤ 2/k := by
  have hk : 0 < k := by linarith
  have ps : p ≤ 1/20 := by nlinarith
  have z : 0 < 1-p := by linarith
  have asmall : α ≤ 1 := by nlinarith
  have sm : k*D ≤ 1/2 := D1.trans (by rw [div_le_iff₀ (by positivity)]; nlinarith)
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ z hk]
  linarith only [p1,sm,ps,mul_le_mul_of_nonneg_right asmall (mul_nonneg hk.le D0)]

theorem width {k α D : ℝ} (h : 20 ≤ k) (p0 : 0 ≤ p) (p1 : k*p ≤ 1)
    (a0 : 0 ≤ α) (a : k*α ≤ 1) (D0 : 0 ≤ D) (D1 : k*D ≤ 4/k^2)
    (eq : α = 1-k*p) :
    let b := (p+α*D)/(1-p)
    |k*(b-p*(1-(k-1)*D))-b| ≤ 20/k^2 := by
  intro b
  have hk : 0 < k := by linarith
  have ps : p ≤ 1/20 := by nlinarith
  have z : 0 < 1-p := by linarith
  have e : k*(b-p*(1-(k-1)*D))-b = ((k-1)*(1-k*p^2)*D-α*p)/(1-p) := by
    unfold b
    rw [eq]
    field_simp
    ring
  have q : 0 ≤ 1-k*p^2 := by nlinarith [mul_le_mul_of_nonneg_right p1 p0]
  have u : (k-1)*(1-k*p^2)*D ≤ 4/k^2 :=
    (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right (by linarith : 0 ≤ k-1) (sub_le_self 1 (by positivity))).trans
        (sub_le_self k zero_le_one)) D0).trans D1
  have v : α*p ≤ 1/k^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_le_mul a p1 (mul_nonneg hk.le p0) zero_le_one]
  rw [e,abs_div,abs_of_pos z,div_le_iff₀ z]
  have t : 4/k^2 ≤ 20/k^2*(1-p) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have f : 1/k^2 ≤ 4/k^2 := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have r : 0 ≤ (k-1)*(1-k*p^2)*D :=
    mul_nonneg (mul_nonneg (by linarith) q) D0
  rw [abs_le]
  constructor <;> linarith [mul_nonneg a0 p0]

end Response.Regular.Channel
