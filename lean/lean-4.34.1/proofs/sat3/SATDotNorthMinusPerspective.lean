module

public import SATDotMomentCurves
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section

/-! Negative generating row as a perspective of a power. Its lower
support and upper chord use the same reported prior value. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Perspective
open Response.ER (UnitInterval)
open Response.SATSign.DotMoment
open Real

def d (v : ℝ) (z : UnitInterval) := 1-v*z.val
def x (v : ℝ) (z : UnitInterval) := (1-z.val)/d v z
def F (v : ℝ) (s : ℕ) (z : UnitInterval) := d v z * x v z ^ s
def slope (v : ℝ) (s : ℕ) (z : UnitInterval) :=
  -v*x v z ^ s + s*x v z^(s-1)*(v*x v z-1)
def price (v : ℝ) (t : ℕ) (z : UnitInterval) := x v z ^ t / d v z
def upper (v : ℝ) (s t : ℕ) (z : UnitInterval) := x v z^(t+1)*(1-x v z^s)

variable {v : ℝ}
theorem d_pos (hv : 0 ≤ v ∧ v < 1) (z : UnitInterval) : 0 < d v z :=
  sub_pos.mpr ((mul_le_of_le_one_right hv.1 z.property.2).trans_lt hv.2)

theorem x_mem (hv : 0 ≤ v ∧ v < 1) (z : UnitInterval) : 0 ≤ x v z ∧ x v z ≤ 1 := by
  refine ⟨div_nonneg (sub_nonneg.mpr z.property.2) (d_pos hv z).le,?_⟩
  apply (div_le_one (d_pos hv z)).mpr
  exact sub_le_sub le_rfl (mul_le_of_le_one_left z.property.1 hv.2.le)

theorem mass (hv : 0 ≤ v ∧ v < 1) (z : UnitInterval) :
    d v z * x v z = 1-z.val := mul_div_cancel₀ _ (d_pos hv z).ne'

theorem tangent (hv : 0 ≤ v ∧ v < 1) (s : ℕ) (z Z : UnitInterval) :
    F v s z + (Z.val-z.val) * slope v s z ≤ F v s Z := by
  have h := mul_le_mul_of_nonneg_left
    (pow_lower_tangent (x_mem hv Z).1 (x_mem hv z).1 s) (d_pos hv Z).le
  have ha : d v Z * (x v Z - x v z) = (Z.val-z.val)*(v*x v z-1) := by
    rw [mul_sub,mass hv]
    have hm := mass hv z
    unfold d at hm ⊢
    linear_combination -hm
  have hb : d v Z = d v z - v*(Z.val-z.val) := by unfold d; ring
  unfold slope F
  apply le_trans _ h
  rw [mul_add (d v Z),mul_left_comm (d v Z) ((s:ℝ)*x v z^(s-1)),ha,hb]
  exact le_of_eq (by ring)

theorem chord (hv : 0 ≤ v ∧ v < 1) (s : ℕ) (Z : UnitInterval) :
    F v (s+1) Z ≤ 1-Z.val := by
  unfold F
  rw [pow_succ',← mul_assoc,mass hv]
  exact mul_le_of_le_one_right (sub_nonneg.mpr Z.property.2)
    (pow_le_one₀ (x_mem hv Z).1 (x_mem hv Z).2)

lemma price_nn (hv : 0 ≤ v ∧ v < 1) (t : ℕ) (z : UnitInterval) : 0 ≤ price v t z :=
  div_nonneg (pow_nonneg (x_mem hv z).1 _) (d_pos hv z).le

lemma pay (hv : 0 ≤ v ∧ v < 1) (s t : ℕ) (z : UnitInterval) :
    (1-z.val)*price v t z - F v (s+1) z * price v t z = upper v s t z := by
  unfold price F upper
  rw [← mass hv z, pow_succ,pow_succ]
  have hd := d_pos hv z
  field_simp

lemma diff (hv : 0 ≤ v ∧ v < 1) (s : ℕ) (z : UnitInterval) :
    1 - x v z^s ≤ (s:ℝ)*(1-x v z) := by
  have h := pow_lower_tangent (x_mem hv z).1 (by norm_num : (0:ℝ) ≤ 1) s
  simp only [one_pow,mul_one] at h
  linarith only [h]

lemma odds (hv : 0 ≤ v ∧ v < 1) (s t : ℕ) (z : UnitInterval) (hz : z.val < 1) :
    upper v s t z ≤ (s:ℝ)*(1-v)*((1-z.val)⁻¹-1) := by
  have h₁ : 1-z.val ≤ d v z :=
    sub_le_sub le_rfl (mul_le_of_le_one_left z.property.1 hv.2.le)
  have h₂ : 1-x v z = ((1-v)*z.val) / d v z := by
    rw [x,one_sub_div (d_pos hv z).ne']
    unfold d
    ring
  have h₃ : 1-x v z ≤ (1-v)*((1-z.val)⁻¹-1) := by
    rw [h₂]
    have hz' := sub_pos.mpr hz
    refine (div_le_div_of_nonneg_left
      (mul_nonneg (sub_nonneg.mpr hv.2.le) z.property.1) hz' h₁).trans ?_
    exact le_of_eq (by field_simp; ring)
  unfold upper
  refine (mul_le_of_le_one_left (sub_nonneg.mpr
    (pow_le_one₀ (x_mem hv z).1 (x_mem hv z).2))
    (pow_le_one₀ (x_mem hv z).1 (x_mem hv z).2)).trans ?_
  rw [mul_assoc]
  exact (diff hv s z).trans (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _))

lemma power_envelope {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (t : ℕ) :
    a^(t+1)*(1-a) ≤ 1/(2.718*((t:ℝ)+1)) := by
  let r : ℝ := (t:ℝ)+1
  have hr : 0 < r := by unfold r; positivity
  have h₀ : a ≤ exp (a-1) := by linarith only [add_one_le_exp (a-1)]
  have h₁ := pow_le_pow_left₀ ha.1 h₀ (t+1)
  rw [← exp_natCast_mul,Nat.cast_add,Nat.cast_one] at h₁
  have h₂ : r*(1-a) ≤ exp (r*(1-a)-1) := by
    linarith only [add_one_le_exp (r*(1-a)-1)]
  have h₃ := mul_le_mul h₁ h₂ (mul_nonneg hr.le (sub_nonneg.mpr ha.2)) (exp_pos _).le
  rw [← exp_add,show ((t:ℝ)+1)*(a-1)+(r*(1-a)-1) = -1 by unfold r; ring,exp_neg] at h₃
  have h₄ : exp 1 ≥ 2.718 := le_trans (by norm_num) exp_one_gt_d9.le
  rw [← div_div]
  apply (le_div_iff₀ hr).mpr
  rw [mul_assoc,mul_comm (1-a)]
  exact h₃.trans (by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) h₄)

lemma flat (hv : 0 ≤ v ∧ v < 1) (s t : ℕ) (z : UnitInterval) :
    upper v s t z ≤ (s:ℝ)/(2.718*((t:ℝ)+1)) := by
  unfold upper
  refine (mul_le_mul_of_nonneg_left (diff hv s z) (pow_nonneg (x_mem hv z).1 _)).trans ?_
  rw [mul_left_comm]
  simpa only [← mul_div_assoc,mul_one] using
    mul_le_mul_of_nonneg_left (power_envelope (x_mem hv z) t) (Nat.cast_nonneg s)

#print axioms tangent
#print axioms odds
#print axioms flat
end Response.SATSign.Middle.NorthFinite.Perspective
