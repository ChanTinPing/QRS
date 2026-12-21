module

public import Response.Regular.Entropy
public import Mathlib.Tactic.Ring
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

def tilt (t x y : ℝ) := 1 + t * (x-y)/(x+y)

/-- A version of the mixed hard/soft tilt valid also when one mass vanishes. -/
theorem tilt_range {t x y : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    1-t ≤ tilt t x y ∧ tilt t x y ≤ 1+t := by
  unfold tilt
  rcases (add_nonneg hx hy).eq_or_lt with z | h
  · rw [← z,div_zero]; constructor <;> linarith
  have lo : -t ≤ t * (x-y)/(x+y) := (le_div_iff₀ h).mpr (by nlinarith)
  have hi : t * (x-y)/(x+y) ≤ t := (div_le_iff₀ h).mpr (by nlinarith)
  constructor <;> linarith

theorem mixed_gap {t x y : ℝ} (ht : 0 ≤ t) (hb : t ≤ 1/2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y * tilt t x y + x / tilt t x y + t/3 * (√x-√y)^2 ≤ x+y := by
  obtain ⟨lo,hi⟩ := tilt_range ht hx hy
  have pos : 0 < tilt t x y := by linarith
  rcases (add_nonneg hx hy).eq_or_lt with z | h
  · have xz : x = 0 := by linarith
    have yz : y = 0 := by linarith
    simp [xz,yz]
  have eq : x+y - (y * tilt t x y + x / tilt t x y) =
      t * ((x-y)^2/(x+y)) * ((1 - t*y/(x+y))/tilt t x y) := by
    field_simp
    unfold tilt
    field_simp
    ring
  have ratio : 1/3 ≤ (1-t*y/(x+y))/tilt t x y := by
    rw [le_div_iff₀ pos]
    have : t*y/(x+y) ≤ 1/2 := (div_le_iff₀ h).mpr (by nlinarith)
    linarith
  have hl : (√x-√y)^2 ≤ (x-y)^2/(x+y) := by
    rw [le_div_iff₀ h]
    calc
      _ ≤ (√x-√y)^2 * (√x+√y)^2 := mul_le_mul_of_nonneg_left
        (by nlinarith [sq_sqrt hx, sq_sqrt hy, mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)])
        (sq_nonneg _)
      _ = _ := by
        rw [← mul_pow]
        congr 1
        nlinarith [sq_sqrt hx,sq_sqrt hy]
  have result := mul_le_mul (mul_le_mul_of_nonneg_left hl ht) ratio (by norm_num)
    (mul_nonneg ht (div_nonneg (sq_nonneg _) h.le))
  linarith only [result,eq]

/-- Weighted version of (6), with x=H_ab, y=r_a W_ab and true for hard labels. -/
def gauge (t x y : ℝ) : Bool → Bool → ℝ
  | false, false => √x * √y
  | true, true => (1-t) * (√x * √y) + t*((x+y)/2)
  | false, true => y * tilt t x y
  | true, false => x / tilt t x y

theorem gauge_bounds {t x y : ℝ} (ht : 0 ≤ t) (hb : t ≤ 1/2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (a b : Bool) :
    0 ≤ gauge t x y a b ∧
    x*y ≤ gauge t x y a b * gauge t x y b a ∧
    gauge t x y a b + gauge t x y b a + t/3 * (√x-√y)^2 ≤ x+y := by
  have pos : 0 < tilt t x y := by linarith [(tilt_range ht hx hy).1]
  have gm : √x * √y * (√x * √y) = x*y := by
    rw [← pow_two, mul_pow, sq_sqrt hx, sq_sqrt hy]
  have gap := mixed_gap ht hb hx hy
  have lo := sq_nonneg (√x - √y)
  have hi := mul_le_mul_of_nonneg_right hb lo
  have sx := sq_sqrt hx
  have sy := sq_sqrt hy
  have extra := mul_nonneg ht lo
  have mul : y * tilt t x y * (x / tilt t x y) = x*y := by field_simp
  cases a <;> cases b <;> simp only [gauge]
  · exact ⟨by positivity, gm.ge, by nlinarith⟩
  · exact ⟨by positivity, mul.ge, gap⟩
  · exact ⟨by positivity, by rw [mul_comm (x / tilt t x y)]; exact mul.ge, by linarith⟩
  · have hg : √x * √y ≤ (1-t) * (√x * √y) + t*((x+y)/2) := by
      nlinarith [congrArg (fun z => t*z) sx, congrArg (fun z => t*z) sy]
    have h0 := mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)
    exact ⟨h0.trans hg, gm.ge.trans (mul_self_le_mul_self h0 hg),
      by nlinarith [congrArg (fun z => t*z) sx, congrArg (fun z => t*z) sy]⟩

/-- Summing the two orientations gives a finite Hellinger gain with
coefficient t/6, without assuming the support is full. -/
theorem gauge_mass {B : Type*} [Fintype B] (hard : B → Bool)
    {t : ℝ} (ht : 0 ≤ t) (hb : t ≤ 1/2)
    (H W : B → B → ℝ) (hx : ∀ a b, 0 ≤ H a b) (hy : ∀ a b, 0 ≤ W a b)
    (sx : ∀ a b, H a b = H b a) (sy : ∀ a b, W a b = W b a)
    (unit : ∑ a, ∑ b, H a b = 1) :
    (∑ a, ∑ b, gauge t (H a b) (W a b) (hard a) (hard b)) +
      t/6 * (∑ a, ∑ b, (√(H a b) - √(W a b))^2) ≤
      (1 + ∑ a, ∑ b, W a b)/2 := by
  let M := fun a b => gauge t (H a b) (W a b) (hard a) (hard b)
  have bound (a b : B) :
      M a b + M b a + t/3 * (√(H a b)-√(W a b))^2 ≤ H a b + W a b := by
    unfold M
    rw [sx b a,sy b a]
    exact (gauge_bounds ht hb (hx _ _) (hy _ _) _ _).2.2
  have agg := Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun b _ => bound a b))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,unit] at agg
  rw [Finset.sum_comm (f := fun a b => M b a)] at agg
  unfold M at agg
  linarith only [agg]

end Response.Regular
