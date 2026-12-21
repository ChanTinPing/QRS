module

public import ZigzagRepairNextClipped
@[expose] public section

/-! A uniform large-intersection test in VI. The group weight is
zero above the middle range and charges one factor per point in
every nonsingleton group below that range. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

def charged (b : ℕ) (D : ℝ) (j : ℕ) :=
  if j < 2 then 1 else if 5*j ≤ 4*b then D^j * (2:ℝ)^(j.choose 2) else 0

theorem charged_nn (b : ℕ) {D : ℝ} (hD : 1 ≤ D) (j : ℕ) : 0 ≤ charged b D j := by
  have : 0 < D := zero_lt_one.trans_le hD
  unfold charged
  split_ifs <;> positivity

theorem middle_power {b j : ℕ} (hj : 5*j ≤ 4*b) {D : ℝ}
    (hD : 1 ≤ D) (dyad : (2:ℝ)^b ≤ D^82) :
    (2:ℝ)^(j.choose 2) ≤ (D^33)^j := by
  have mul : 5*(j.choose 2) ≤ b*(2*j) := by
    have h := Nat.choose_two_right j
    have h' : 2*j.choose 2 ≤ j*j := by
      rw [h]
      exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
    nlinarith only [h',Nat.mul_le_mul_right j hj]
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity : 0 ≤ (D^33)^j)
  calc
    _ = (2:ℝ)^(5*(j.choose 2)) := by rw [mul_comm, pow_mul]
    _ ≤ (2:ℝ)^(b*(2*j)) := pow_le_pow_right₀ (by norm_num) mul
    _ ≤ (D^82)^(2*j) := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) dyad _
    _ ≤ _ := by
      rw [← pow_mul,← pow_mul,← pow_mul]
      exact pow_le_pow_right₀ hD (by omega)

set_option maxRecDepth 4096 in
theorem charged_slots {b j u : ℕ} {D : ℝ}
    (hd : (2:ℝ)^10 ≤ D) (hn : (n:ℝ) = D^40)
    (dyad : (2:ℝ)^b ≤ D^82) (bs : (b:ℝ)^2 ≤ D)
    (room : (n:ℝ)/2 ≤ ((n-u:ℕ):ℝ)) (hu : u ≤ b) (hj : 2 ≤ j) :
    (n:ℝ) * (b:ℝ)^j * (charged b D j * (u.descFactorial j:ℝ) * (((n-u:ℕ):ℝ)⁻¹)^j) ≤
      1/D := by
  have hD : 1 ≤ D := (by norm_num : (1:ℝ) ≤ 2^10).trans hd
  have dp : 0 < D := zero_lt_one.trans_le hD
  have room' : 0 < ((n-u:ℕ):ℝ) := by rw [hn] at room; exact lt_of_lt_of_le (by positivity) room
  have ds : (u.descFactorial j:ℝ) ≤ (b:ℝ)^j := by
    exact_mod_cast (Nat.descFactorial_le_pow u j).trans (Nat.pow_le_pow_left hu j)
  have den : (((n-u:ℕ):ℝ)⁻¹) ≤ D/D^40 := by
    rw [inv_eq_one_div,← hn]
    apply (div_le_div_iff₀ room' (by rw [hn]; positivity)).mpr
    have hd' : 2 ≤ D := (by norm_num : (2:ℝ) ≤ 2^10).trans hd
    linarith only [room,mul_le_mul_of_nonneg_right hd' room'.le]
  unfold charged
  rw [ite_eq_right (not_lt_of_ge hj)]
  by_cases h : 5*j ≤ 4*b
  · rw [ite_eq_left h,hn]
    suffices ∀ m : ℕ, (2:ℝ)^(j.choose 2) ≤ (D^m)^j → 41+(3+m)*j ≤ 40*j →
        D^40 * (b:ℝ)^j * (D^j * 2^(j.choose 2) * (u.descFactorial j:ℝ) *
          (((n-u:ℕ):ℝ)⁻¹)^j) ≤ 1/D by
      by_cases small : j < 20
      · apply this 1 _ (by omega)
        rw [pow_one]
        refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hd j)
        rw [← pow_mul]
        apply pow_le_pow_right₀ (by norm_num)
        rw [Nat.choose_two_right]
        nlinarith [Nat.mul_le_mul_left j (show j-1 ≤ 20 by omega),
          Nat.mul_div_le (j*(j-1)) 2]
      apply this 33 (middle_power h hD dyad) (by omega)
    intro m hpow hm
    calc
      _ ≤ D^40 * (b:ℝ)^j * (D^j * (D^m)^j * (b:ℝ)^j * (D / D^40)^j) := by gcongr
      _ = D^40 * ((b:ℝ)^2)^j * D^j * (D^m)^j * D^j / (D^40)^j := by rw [div_pow]; ring
      _ ≤ D^40 * D^j * D^j * (D^m)^j * D^j / (D^40)^j := by gcongr
      _ ≤ 1/D := by
        apply (div_le_div_iff₀ (by positivity) dp).mpr
        rw [one_mul,← pow_mul,← pow_mul]
        conv_lhs => rhs; rw [← pow_one D]
        simp only [← pow_add]
        exact pow_le_pow_right₀ hD (by nlinarith only [hm])
  rw [ite_eq_right h]
  simp only [zero_mul,mul_zero]
  positivity

end Witness

end Response.Zigzag.Replica.FibreRepair
