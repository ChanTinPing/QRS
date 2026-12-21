module

public import Response.SAT.Ratio
@[expose] public section
open Complex
noncomputable section
namespace Response.SAT.Disk

variable {a b u v x y : ℝ} {k p : ℂ}

theorem minor_left (hk : 0 ≤ k.re) {w : ℝ} (hw : 0 ≤ w) :
    ‖k‖ * (1+‖k‖*w)^2 ≤ 2*‖k‖ * ‖1+k*w‖^2 := by
  have he : ‖1+k*w‖^2 = 1 + 2*k.re*w + ‖k‖^2*w^2 := by
    simpa only [Complex.ofReal_one,one_pow,mul_comm (w:ℂ) k] using
      (affine_sq k 1 w).trans (by ring : _ = 1+2*k.re*w+‖k‖^2*w^2)
  rw [he]
  nlinarith only [mul_nonneg (norm_nonneg k) (sq_nonneg (1-‖k‖*w)),
    mul_nonneg (norm_nonneg k) (mul_nonneg hk hw)]

theorem neg_left (hk : 0 ≤ k.re) (hu : 0 ≤ u*x) (hv : 0 ≤ v*y) :
    ‖negTest k u v x y‖ ≤ 4 * backward ‖k‖ u v x y := by
  have he := ratio_le (by norm_num : (0:ℝ) ≤ 2) (norm_nonneg k)
    (show 0 < 1+‖k‖*(u*x) by positivity) (show 0 < 1+‖k‖*(v*y) by positivity)
    (minor_left hk hu) (minor_left hk hv)
  norm_num [backward,negTest,mul_assoc] at he ⊢
  exact he

def dc (a b : ℂ) (u x : ℝ) := a*u+b*x-(a*u)*(b*x)
def posTest (a b : ℂ) (u v x y : ℝ) := ratio (a*b) (dc a b u x) (dc a b v y)
def change (a : ℝ) (p : ℂ) := a*min ‖1-p‖ 1

theorem change_mem (ha : a ∈ Set.Ioc (0:ℝ) 1) (hp : ‖p‖ < 1) :
    change a p ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨mul_pos ha.1 (lt_min (retention hp).1 zero_lt_one),
    (mul_le_of_le_one_right ha.1.le (min_le_right _ _)).trans ha.2⟩

theorem times_mem (ha : a ∈ Set.Ioc (0:ℝ) 1) (hu : u ∈ Set.Ioc (0:ℝ) 1) :
    a*u ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨mul_pos ha.1 hu.1,(mul_le_of_le_one_right ha.1.le hu.2).trans ha.2⟩

theorem pos_entry (ha : a ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (hu : u ∈ Set.Ioc (0:ℝ) 1) (hx : x ∈ Set.Ioc (0:ℝ) 1) (hp : ‖p‖ < 1) :
    ‖(a:ℂ)*(1-p)*b‖ * (join (change a p*u) (b*x))^2 ≤
      2*(change a p*b)*‖dc ((a:ℂ)*(1-p)) b u x‖^2 := by
  have he : dc ((a:ℂ)*(1-p)) b u x = ↑(b*x) + ↑(a*u*(1-b*x))*(1-p) := by
    unfold dc
    push_cast
    ring
  have hh : join (change a p*u) (b*x) = b*x + a*u*(1-b*x)*min ‖1-p‖ 1 := by
    unfold join change; ring
  have hh' := times_mem hb hx
  have ht := plus_estimate hp hh'.1.le
    (mul_nonneg (times_mem ha hu).1.le (sub_nonneg.mpr hh'.2))
  rw [he,hh,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg ha.1.le,Real.norm_of_nonneg hb.1.le]
  unfold change
  nlinarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg ha.1.le hb.1.le)]

theorem pos_left (ha : a ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (hu : u ∈ Set.Ioc (0:ℝ) 1) (hv : v ∈ Set.Ioc (0:ℝ) 1)
    (hx : x ∈ Set.Ioc (0:ℝ) 1) (hy : y ∈ Set.Ioc (0:ℝ) 1) (hp : ‖p‖ < 1) :
    ‖posTest ((a:ℂ)*(1-p)) b u v x y‖ ≤ 4 * forward (change a p) b u v x y := by
  have hh := change_mem ha hp
  have he := ratio_le (by norm_num : (0:ℝ) ≤ 2) (times_mem hh hb).1.le
    (join_pos (times_mem hh hu) (times_mem hb hx))
    (join_pos (times_mem hh hv) (times_mem hb hy))
    (pos_entry ha hb hu hx hp) (pos_entry ha hb hv hy hp)
  norm_num [posTest,forward] at he ⊢
  exact he
end Response.SAT.Disk
