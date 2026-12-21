module

public import Response.SAT.Compare
@[expose] public section
open Complex
noncomputable section
namespace Response.SAT.Disk.Geo
variable {r s a b t : ℝ} {p : ℂ}

theorem bounds (hr : 0 ≤ r) (hs : 0 ≤ s) (hp : ‖p‖ ≤ 1) :
    r ≤ ‖(r:ℂ)+s*(1-p)‖ ∧ s*‖1-p‖ ≤ ‖(r:ℂ)+s*(1-p)‖ ∧
    (r+s)*‖1-p‖ ≤ 2*‖(r:ℂ)+s*(1-p)‖ := by
  have hn : 0 ≤ (1-p).re := by
    rw [sub_re,one_re]; exact sub_nonneg.mpr (re_le_norm p |>.trans hp)
  have he := affine_sq (1-p) r s
  have hh : r ≤ ‖(r:ℂ)+s*(1-p)‖ := by
    nlinarith [norm_nonneg ((r:ℂ)+s*(1-p)), mul_nonneg (mul_nonneg hr hs) hn,
      mul_nonneg (sq_nonneg s) (sq_nonneg ‖1-p‖)]
  refine ⟨hh,?_,?_⟩
  · nlinarith [norm_nonneg ((r:ℂ)+s*(1-p)),mul_nonneg (mul_nonneg hr hs) hn]
  have hw := norm_sub_le ((r:ℂ)+s*(1-p)) (r*p)
  rw [show (r:ℂ)+s*(1-p)-r*p = ↑(r+s)*(1-p) by push_cast; ring,
    norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (add_nonneg hr hs),
    Complex.norm_real,Real.norm_of_nonneg hr] at hw
  nlinarith

def den (t : ℝ) (A B : ℂ) := A+(1-A)*t*B
def pole (i : ℕ) (t : ℝ) (A B : ℂ) :=
  if t = 0 then B else A*B/den t A B * (A*(1-t*B)/den t A B)^i

theorem left (ha : a ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (ht : t ∈ Set.Ioc (0:ℝ) 1) (hp : ‖p‖ ≤ 1) :
    let A := (a:ℂ)*(1-p)
    0 < ‖den t A b‖ ∧ ‖A*b‖ ≤ 2*‖den t A b‖ ∧ ‖A*(1-t*(b:ℂ))‖ ≤ ‖den t A b‖ := by
  have hr := mul_pos ht.1 hb.1
  have hu : 0 ≤ 1-t*b := sub_nonneg.mpr ((mul_le_of_le_one_left hb.1.le ht.2).trans hb.2)
  obtain ⟨h₁,h₂,h₃⟩ := bounds hr.le (mul_nonneg hu ha.1.le) hp
  rw [show (↑(t*b):ℂ)+↑((1-t*b)*a)*(1-p)=den t ((a:ℂ)*(1-p)) b by
    unfold den; push_cast; ring] at h₁ h₂ h₃
  refine ⟨hr.trans_le h₁,?_,?_⟩
  · rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg ha.1.le,Real.norm_of_nonneg hb.1.le]
    have h : a*b ≤ t*b+(1-t*b)*a := by
      nlinarith [ha.1,hb.2,mul_nonneg hr.le (sub_nonneg.mpr ha.2)]
    exact le_trans (by linarith only [mul_le_mul_of_nonneg_right h (norm_nonneg (1-p))]) h₃
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.1.le,
    ← ofReal_mul,← Complex.ofReal_one,← ofReal_sub,Complex.norm_real,Real.norm_of_nonneg hu]
  simpa only [ofReal_one,mul_assoc,mul_comm,mul_left_comm] using h₂

theorem right (ha : a ∈ Set.Ioc (0:ℝ) 1) (hb : b ∈ Set.Ioc (0:ℝ) 1)
    (ht : t ∈ Set.Ioc (0:ℝ) 1) (hp : ‖p‖ ≤ 1) :
    let B := (b:ℂ)*(1-p)
    0 < ‖den t a B‖ ∧ ‖(a:ℂ)*B‖ ≤ 2*‖den t a B‖ ∧ ‖(a:ℂ)*(1-t*B)‖ ≤ ‖den t a B‖ := by
  have hr := mul_pos ht.1 hb.1
  have hu : 0 ≤ 1-t*b := sub_nonneg.mpr ((mul_le_of_le_one_left hb.1.le ht.2).trans hb.2)
  have h := (bounds ha.1.le (mul_nonneg (sub_nonneg.mpr ha.2) hr.le) hp).1
  rw [show (a:ℂ)+↑((1-a)*(t*b))*(1-p)=den t a ((b:ℂ)*(1-p)) by
    unfold den; push_cast; ring] at h
  refine ⟨ha.1.trans_le h,?_,?_⟩
  · rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ha.1.le,
      Real.norm_of_nonneg hb.1.le]
    have hn : b*‖1-p‖ ≤ 2 := by
      nlinarith [hb.2,norm_nonneg (1-p),norm_sub_le (1:ℂ) p,norm_one (α := ℂ)]
    nlinarith [ha.1]
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha.1.le]
  apply le_trans _ h
  apply mul_le_of_le_one_right ha.1.le
  rw [show 1-(t:ℂ)*(↑b*(1-p))=↑(1-t*b)+↑(t*b)*p by push_cast; ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg hu,Real.norm_of_nonneg hr.le]
  nlinarith
end Response.SAT.Disk.Geo
