module

public import Response.ER.Star
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section
open Real
noncomputable section
namespace Response.ER.Reverse

def inv (k : ℕ) (x y : ℝ) := (q k x y)⁻¹
def det (k : ℕ) (x t y z : ℝ) := inv k x y * inv k t z - inv k t y * inv k x z

variable {x t y z v : ℝ} {k : ℕ}
theorem range (hk : 2 ≤ k) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    1/2 ≤ q k x y ∧ q k x y ≤ 1 := by
  have h2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0:ℝ) < k := by linarith
  have ha := sub_nonneg.mpr hx.2
  have hb := sub_nonneg.mpr hy.2
  unfold q
  constructor
  · have h : (1-x)*(1-y)/k ≤ 1/2 := by
      rw [div_le_iff₀ hp]
      nlinarith [mul_nonneg hx.1 hb,hy.1]
    linarith
  exact sub_le_self _ (by positivity)

theorem bound (hk : 2 ≤ k) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    1 ≤ inv k x y ∧ inv k x y ≤ 2 := by
  obtain ⟨h1,h2⟩ := range hk hx hy
  have hp : 0 < q k x y := by linarith
  unfold inv
  exact ⟨one_le_inv₀ hp |>.mpr h2,(inv_le_iff_one_le_mul₀ hp).mpr (by linarith)⟩

theorem det_id (hk : 2 ≤ k) (hx : x ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    det k x t y z = (x-t)*(y-z)/k * (inv k x y * inv k t y) * (inv k x z * inv k t z) := by
  have hp : 0 < q k x y := by linarith [(range hk hx hy).1]
  have hq : 0 < q k t y := by linarith [(range hk ht hy).1]
  have hr : 0 < q k x z := by linarith [(range hk hx hz).1]
  have hs : 0 < q k t z := by linarith [(range hk ht hz).1]
  have he : q k t y * q k x z - q k x y * q k t z = (x-t)*(y-z)/k := by
    unfold q; ring
  unfold det inv
  rw [← he]
  field_simp


theorem norm (hk : 2 ≤ k) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |inv k x y| ≤ 2 := by
  obtain ⟨h1,h2⟩ := bound hk hx hy
  exact abs_le.mpr ⟨by linarith,h2⟩

theorem det_le (hk : 2 ≤ k) (hx : x ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hz : z ∈ Set.Icc (0:ℝ) 1) :
    |det k x t y z| ≤ 8 * |x-t| * |y-z| := by
  rw [det_id hk hx ht hy hz]
  simp only [abs_mul,abs_div,Nat.abs_cast]
  have hp : (2:ℝ) ≤ k := by exact_mod_cast hk
  calc
    _ ≤ |x-t| * |y-z| / 2 * (2*2) * (2*2) := by
      gcongr <;> first | exact hp | apply norm hk <;> assumption
    _ = _ := by ring

theorem inv_diff (hk : 2 ≤ k) (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    |inv k x y - inv k x v| ≤ 8 * |y-v| := by
  have hd := det_le hk hx (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 by simp) hy hv
  have he : inv k 1 v = 1 := by simp [inv,q]
  have hf : inv k 1 y = 1 := by simp [inv,q]
  rw [det,he,hf,mul_one,one_mul] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right
    (by have : |x-1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
        linarith) (abs_nonneg _))
end Response.ER.Reverse
