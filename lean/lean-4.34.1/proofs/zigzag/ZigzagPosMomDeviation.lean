module

public import ZigzagPosMomSafe
public import ZigzagShadowHits
@[expose] public section

/-! The normalization change costs half the slack. A failed threshold
then forces a large centered count on the discarded labels. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
open Slots Shadow
variable {n x b k f : ℕ} {V : Block n} {P : Finset (Block x)}

theorem count_form (b : ℕ) (G : Graph n) :
    Y b G = ((count b G:ℝ) - expected n b)/√(expected n b) := by
  rw [Y,← miss_sum]

theorem mean_gap (V : Block n) (b : ℕ) :
    meanHits (kept V b)ᶜ = expected n b - expected V.card b := by
  have hv : V.card ≤ n := by simpa using card_le_univ V
  rw [meanHits,card_compl,Zigzag.size,kept_card,Nat.cast_sub (Nat.choose_mono _ hv),
    expected,expected,sub_div]

set_option maxHeartbeats 600000 in
theorem deviation {z η L ρ D C X H R : ℝ}
    (ep : 0 < η) (cp : 0 < C) (dp : 0 < D) (le : C ≤ D)
    (gap : D-C ≤ ρ*D) (shift : |z+η| * ρ ≤ η/2) (budget : L ≤ η/2*√D)
    (actual : z+3*η ≤ (H-D)/√D) (low : (R-C)/√C < z+η) (added : H ≤ X+L) :
    η^2*D ≤ (X-D-(R-C))^2 := by
  have hs := Real.sqrt_pos.mpr dp
  have ht := Real.sqrt_pos.mpr cp
  have t := Real.sqrt_le_sqrt le
  have dx := Real.sq_sqrt dp.le
  have cx := Real.sq_sqrt cp.le
  have dif : √D - √C ≤ ρ*√D := by
    apply le_of_mul_le_mul_right _ hs
    rw [mul_assoc,← sq,dx]
    nlinarith only [gap,dx,cx,mul_nonneg ht.le (sub_nonneg.mpr t)]
  have norm : (z+η)*√C ≤ (z+η)*√D + η/2*√D := by
    have v := calc
      -(z+η)*(√D-√C) ≤ |z+η| * (√D-√C) :=
        mul_le_mul_of_nonneg_right (neg_le_abs _) (sub_nonneg.mpr t)
      _ ≤ |z+η| * (ρ*√D) := mul_le_mul_of_nonneg_left dif (abs_nonneg _)
      _ ≤ η/2*√D := by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right shift hs.le
    linarith only [v]
  rw [le_div_iff₀ hs] at actual
  rw [div_lt_iff₀ ht] at low
  have need : η*√D ≤ X-D-(R-C) := by linarith only [norm,actual,low,added,budget]
  simpa only [mul_pow,dx] using pow_le_pow_left₀ (mul_nonneg ep.le hs.le) need 2

#print axioms deviation

end CountGate

end Response.Zigzag.Replica.FibreRepair
