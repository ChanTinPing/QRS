module

public import ZigzagPosMomTagEdge
@[expose] public section

/-! Scalar remainder of the count shift. It is enough that the tag
intensity agrees with the number of forced classes up to x^(2/3). -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate

def scoreShift (x b : ℕ) (s : ℝ) := s/√(expected x b)
def driftCap (x : ℕ) := (x:ℝ)^((2:ℝ)/3)

theorem drift_bound {m J F t Z D K : ℝ} (mn : 0 ≤ m) (tn : 0 ≤ t) (ts : t ≤ 1)
    (qn : 0 ≤ J) (q : J ≤ m*Z) (d : |J-F| ≤ D)
    (err : |exp (-t)-(1+(-t)+(-t)^2/2)| ≤ K*t^3) :
    |tagDrift m J F t-t^2*m/2| ≤ K*t^3*m+t^2*(m*Z)+t*D := by
  have e : tagDrift m J F t-t^2*m/2 =
      (exp (-t)-(1+(-t)+(-t)^2/2))*m - (exp (-t)-1-(-t))*J + t*(J-F) := by
    unfold tagDrift
    ring
  have u := Real.abs_exp_sub_one_sub_id_le (show |-t| ≤ 1 by rw [abs_neg,abs_of_nonneg tn]; exact ts)
  rw [neg_sq] at u
  rw [e]
  refine (abs_add_le ..).trans (add_le_add ((abs_sub ..).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul,abs_of_nonneg mn]
    exact mul_le_mul_of_nonneg_right err mn
  · rw [abs_mul,abs_of_nonneg qn]
    exact mul_le_mul u q qn (sq_nonneg _)
  · rw [abs_mul,abs_of_nonneg tn]
    exact mul_le_mul_of_nonneg_left d tn

theorem shift_order {x b : ℕ → ℕ} {δ : ℝ} (h : Peak x b (1+δ)) {s : ℝ} (sp : 0 < s) :
    OrderAt x (fun i => scoreShift (x i) (b i) s) (-(1+δ)/2) := by
  have q := (OrderAt.fixed h.large sp).div (h.amount.power (1/2))
  rw [show (0:ℝ)-(1/2)*(1+δ) = -(1+δ)/2 by ring] at q
  simpa only [scoreShift,Real.sqrt_eq_rpow] using q

theorem drift_window {x b : ℕ → ℕ} {δ s ε : ℝ} {Z : ℕ → ℝ}
    (h : Peak x b (1+δ)) (hz : OrderAt x Z (-δ)) (phase : 1/3 < δ) (sp : 0 < s) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ J F : ℝ, 0 ≤ J → J ≤ expected (x i) (b i)*Z i →
      |J-F| ≤ driftCap (x i) →
      |tagDrift (expected (x i) (b i)) J F (scoreShift (x i) (b i) s)-s^2/2| ≤ ε := by
  obtain ⟨K,kp,rem⟩ := exp_quadratic_error
  have t := shift_order h sp
  have tp := t.zero h.large (by linarith)
  have d := (OrderAt.base h.large).power ((2:ℝ)/3)
  have p := ((OrderAt.fixed h.large kp).mul (t.nat 3)).mul h.amount
  have q := (t.nat 2).mul (h.amount.mul hz)
  have r := t.mul d
  have total := ((p.add q h.large).add r h.large).zero h.large
    (max_lt (max_lt (by norm_num; linarith) (by norm_num; linarith)) (by linarith))
  have neg : Tendsto (fun i => -scoreShift (x i) (b i) s) atTop (𝓝 0) := by simpa using tp.neg
  filter_upwards [t.pos,tp.eventually (gt_mem_nhds zero_lt_one),neg.eventually rem,
    total.eventually (gt_mem_nhds ep),h.amount.pos] with i pos sm err cost mp J F jn j d
  rw [abs_neg,abs_of_nonneg pos.le] at err
  have q₀ := drift_bound mp.le pos.le sm.le jn j d err
  have e : (scoreShift (x i) (b i) s)^2*expected (x i) (b i) = s^2 := by
    rw [scoreShift,div_pow,sq_sqrt mp.le,div_mul_cancel₀ _ mp.ne']
  rw [e] at q₀
  exact q₀.trans cost.le

#print axioms drift_window
end CountGate

end Response.Zigzag.Replica.FibreRepair
