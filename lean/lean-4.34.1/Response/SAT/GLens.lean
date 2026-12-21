module

public import Response.SAT.GSimple
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT.Frame

def lens (t y : ℝ) := 1/(1-t*y)
def blend (f : ℝ → ℝ) :=
  0.48806*f 0 + 0.06759*f 0.2 + 0.15818*f 0.54 + 0.28277*f 0.56 + 0.00340*f 0.99
def five (y : ℝ) := blend (fun t => lens t y)
def coeff (n : ℕ) := blend (fun t => t^n)

theorem lens_order {x y t : ℝ} (ht : t ∈ Set.Ico (0:ℝ) 1) (hx : x ≤ y) (hy : y ≤ 1) :
    lens t x ≤ lens t y :=
  one_div_le_one_div_of_le
    (sub_pos.mpr ((mul_le_of_le_one_right ht.1 hy).trans_lt ht.2))
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hx ht.1) _)

theorem blend_order {f h : ℝ → ℝ} (hh : ∀ t ∈ Set.Ico (0:ℝ) 1, f t ≤ h t) :
    blend f ≤ blend h := by
  unfold blend
  linarith only [hh 0 (by norm_num),hh 0.2 (by norm_num),hh 0.54 (by norm_num),
    hh 0.56 (by norm_num),hh 0.99 (by norm_num)]

theorem profile_five : Profile five where
  meas := by unfold five blend lens; fun_prop
  bound := by
    intro x hx
    have hh : five 0 ≤ five x :=
      blend_order (fun _ ht => lens_order ht hx.1 hx.2.le)
    have hu : five x ≤ five 1 :=
      blend_order (fun _ ht => lens_order ht hx.2.le le_rfl)
    exact ⟨le_trans (by norm_num [five,blend,lens]) hh,
      hu.trans (by norm_num [five,blend,lens])⟩

theorem coeff_nn (n : ℕ) : 0 ≤ coeff n :=
  le_trans (by simp [blend] : 0 ≤ blend (fun _ => 0))
    (blend_order (fun _ ht => pow_nonneg ht.1 n))

theorem five_series {y : ℝ} (hy : y ∈ Set.Ico (0:ℝ) 1) :
    HasSum (fun n => coeff n*y^n) (five y) := by
  have hh (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) :
      HasSum (fun n : ℕ => t^n*y^n) (lens t y) := by
    simp only [← mul_pow,lens,one_div]
    exact hasSum_geometric_of_lt_one (mul_nonneg ht.1 hy.1)
      ((mul_le_of_le_one_right ht.1 hy.2.le).trans_lt ht.2)
  have he := (((((hh 0 (by norm_num)).mul_left 0.48806).add
    ((hh 0.2 (by norm_num)).mul_left 0.06759)).add
    ((hh 0.54 (by norm_num)).mul_left 0.15818)).add
    ((hh 0.56 (by norm_num)).mul_left 0.28277)).add
    ((hh 0.99 (by norm_num)).mul_left 0.00340)
  apply he.congr_fun
  intro n
  unfold coeff blend
  ring
end Response.SAT.Frame