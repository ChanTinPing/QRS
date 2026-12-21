module

public import ZigzagPosMomGateTail
@[expose] public section

/-! A common finite list of Laplace tests compares shifted upper
events. The exponential tail bound applies on the whole real line. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate

def slope (r : ℕ) (δ : ℝ) := 8 / (2^r * δ)
def probe (r : ℕ) (z δ y : ℝ) := (1-exp (slope r δ*(z-y)))/8
def gate (r j : ℕ) (z δ y : ℝ) := approx r j (probe r z δ y)
def step (z y : ℝ) : ℝ := if z ≤ y then 1 else 0
def rate (r j : ℕ) (δ : ℝ) := degree r j*slope r δ
def factor (r j : ℕ) (z δ : ℝ) := exp (rate r j δ*z-degree r j*log 4)

theorem probe_bounds (r : ℕ) {δ : ℝ} (dp : 0 < δ) (z y : ℝ) (large : 8 ≤ (2:ℝ)^r) :
    (z+δ ≤ y → probe r z δ y ∈ Set.Icc (0:ℝ) 1 ∧ (1/4:ℝ) ≤ 2^r*probe r z δ y) ∧
    (y ≤ z-δ → (1/4:ℝ) ≤ 2^r*(-probe r z δ y)) := by
  let a := slope r δ
  have ap : 0 < a := by unfold a slope; positivity
  have m : 2^r*(a*δ) = 8 := by unfold a slope; field_simp
  constructor
  · intro h
    have u : a*(z-y) ≤ -(a*δ) := by linarith only [mul_le_mul_of_nonneg_left h ap.le]
    have c : 1+a*δ ≤ 2 := by
      have := mul_le_mul_of_nonneg_right large (show 0 ≤ a*δ by positivity)
      linarith only [this,m]
    have t := mul_le_mul_of_nonneg_right (add_one_le_exp (a*δ)) (exp_pos (-(a*δ))).le
    rw [← exp_add,add_neg_cancel,exp_zero] at t
    have s := mul_le_mul_of_nonneg_left (exp_le_exp.mpr u) (show 0 ≤ a*δ+1 by positivity)
    have b := mul_le_mul_of_nonneg_right c
      (sub_nonneg.mpr (exp_le_one_iff.mpr (u.trans (by linarith [mul_pos ap dp]))))
    have e : a*δ ≤ 2*(1-exp (a*(z-y))) := by linarith only [s,t,b]
    have g := mul_le_mul_of_nonneg_left e (show 0 ≤ (2:ℝ)^r by positivity)
    change (1-exp (a*(z-y)))/8 ∈ Set.Icc (0:ℝ) 1 ∧ (1/4:ℝ) ≤ 2^r*((1-exp (a*(z-y)))/8)
    exact ⟨⟨by linarith [mul_pos ap dp],by linarith [exp_pos (a*(z-y))]⟩,by linarith only [m,g]⟩
  intro h
  have e : a*δ ≤ exp (a*(z-y))-1 := by
    linarith only [mul_le_mul_of_nonneg_left h ap.le,add_one_le_exp (a*(z-y))]
  have q := mul_le_mul_of_nonneg_left e (show 0 ≤ (2:ℝ)^r by positivity)
  change (1/4:ℝ) ≤ 2^r*(-((1-exp (a*(z-y)))/8))
  linarith only [m,q]

theorem gate_lower (r j : ℕ) {δ : ℝ} (dp : 0 < δ) (z y : ℝ) (large : 8 ≤ (2:ℝ)^r) :
    step (z+δ) y ≤ gate r j z δ y+0.9^j := by
  unfold step gate
  split
  · rename_i h
    obtain ⟨a,b⟩ := (probe_bounds r dp z y large).1 h
    linarith only [(approx_close r j a b).1]
  unfold approx
  positivity

theorem gate_upper (r j : ℕ) {δ : ℝ} (dp : 0 < δ) (z y : ℝ) (large : 8 ≤ (2:ℝ)^r) :
    gate r j z δ y ≤ step (z-δ) y+0.9^j+factor r j z δ*exp (-rate r j δ*y) := by
  let a := slope r δ
  let x := probe r z δ y
  have pn : 0 ≤ factor r j z δ*exp (-rate r j δ*y) := by unfold factor; positivity
  have sn : 0 ≤ step (z-δ) y := by unfold step; split <;> norm_num
  change approx r j x ≤ _
  by_cases h : |x| ≤ 1
  · refine le_trans ?_ (le_add_of_nonneg_right pn)
    unfold step
    split
    · exact (approx_le r j h).trans (le_add_of_nonneg_right (by positivity))
    · rename_i low
      have q := (probe_bounds r dp z y large).2 (le_of_not_ge low)
      have yn : 0 ≤ -x := nonneg_of_mul_nonneg_right
        ((show (0:ℝ) ≤ 1/4 by norm_num).trans q) (by positivity : (0:ℝ)<2^r)
      have e := (approx_close r j (x:=-x) ⟨yn,by linarith [(abs_le.mp h).1]⟩ q).2
      simpa only [neg_neg,zero_add] using e
  let M := exp (a*(z-y))/4
  have xn : x < -1 := by
    have h₁ : x ≤ 1 := by unfold x probe; linarith [exp_pos (slope r δ*(z-y))]
    exact lt_of_not_ge (fun z => h (abs_le.mpr ⟨z,h₁⟩))
  have e : 2*|x| ≤ M := by
    rw [abs_of_neg (by linarith : x < 0)]
    unfold x probe M a
    linarith
  have mp : 2 ≤ M := by linarith [neg_le_abs x]
  refine (approx_tail r j x M mp e).trans ?_
  have t : M^(degree r j) = factor r j z δ*exp (-rate r j δ*y) := by
    unfold M factor rate a
    rw [div_pow,← exp_natCast_mul,← exp_add]
    conv_lhs => rhs; rw [← exp_log (by norm_num : (0:ℝ) < 4),← exp_natCast_mul]
    rw [← exp_sub]
    congr 1
    ring
  exact t.trans_le (le_add_of_nonneg_left (by positivity))

#print axioms gate_lower
#print axioms gate_upper
end CountGate

end Response.Zigzag.Replica.FibreRepair
