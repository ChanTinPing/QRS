module

public import SATDotNorthMinusJensen
public import SATDotNorthMinusPrior
public import SATDotNorthMinusPack
@[expose] public section

/-! Two global upper planes for the oriented negative surrogate row.
Use actual degrees s >= 2 here, not s offset to start at zero. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Arms
open Response.SAT Response.SATSign.DotMoment
open Response.SATModel.Boundary (prior)
open Finset

def negRead (μ : ChannelLaw) (s t : ℕ) :=
  ∑ i, w i * v i^(s+t) * Perspective.gain (Perspective.report μ) (v i) s t

variable {μ : ChannelLaw}

theorem negRead_nonneg (hc : Calibrated prior μ) (s t : ℕ) : 0 ≤ negRead μ s t :=
  sum_nonneg fun i _ => mul_nonneg
    (mul_nonneg (w_nonneg i) (pow_nonneg (v_mem i).1 _))
    (Perspective.jensen (Perspective.report_calibrated hc) (v_mem i) s t)

theorem negRead_upper (hc : Calibrated prior μ) {s : ℕ} (hs : 1 ≤ s) (t : ℕ) :
    negRead μ s t ≤ ((s:ℝ)-1) * Minus.unit V s t := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  have h := Perspective.report_calibrated hc
  unfold Minus.unit
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg s)]
  apply le_min
  · unfold Minus.gap V
    rw [← sum_sub_distrib,mul_sum,mul_sum]
    apply sum_le_sum
    intro i _
    refine (mul_le_mul_of_nonneg_left
      (Perspective.paid h (v_mem i) Perspective.odds_bound.1 Perspective.odds_bound.2 s t)
      (mul_nonneg (w_nonneg i) (pow_nonneg (v_mem i).1 _))).trans ?_
    rw [pow_succ (v i) (s+1+t)]
    exact le_of_eq (by ring)
  · unfold V
    rw [sum_div,mul_sum]
    apply sum_le_sum
    intro i _
    refine (mul_le_mul_of_nonneg_left
      (Perspective.free h (v_mem i) s t)
      (mul_nonneg (w_nonneg i) (pow_nonneg (v_mem i).1 _))).trans ?_
    exact le_of_eq (by ring)

def negWeight (s : ℕ) := (s:ℝ)*((s:ℝ)-1)

theorem row_square (hc : Calibrated prior μ) {s : ℕ} (hs : 2 ≤ s) (t : ℕ) :
    negRead μ s t ^ 2 / negWeight s ≤ 0.41^2 * Minus.gap V (s+t)^2 := by
  have hs' : (1:ℝ) < s := by exact_mod_cast hs
  have hp := sub_pos.mpr hs'
  have h := (negRead_upper hc (by omega : 1 ≤ s) t).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hp.le)
  rw [negWeight,div_le_iff₀ (by positivity)]
  refine (pow_le_pow_left₀ (negRead_nonneg hc _ _) h 2).trans ?_
  rw [mul_pow,mul_pow,mul_comm (((s:ℝ)-1)^2),pow_two ((s:ℝ)-1)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hp.le)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))

theorem row_linear (hc : Calibrated prior μ) {s : ℕ} (hs : 2 ≤ s) (t : ℕ) (c : ℕ → ℝ) :
    2 * c (t+1)^2 * negRead μ s t / negWeight s ≤ Minus.term V c s t := by
  have hs' : (1:ℝ) < s := by exact_mod_cast hs
  have hp := sub_pos.mpr hs'
  unfold negWeight Minus.term
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (negRead_upper hc (by omega : 1 ≤ s) t) (by positivity)) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

theorem negSquare (hc : Calibrated prior μ) (hv : Minus.Decreasing V)
    {M : ℕ} (hM : 400 ≤ M) :
    (1 / 0.095) * (∑ s ∈ Ico 98 M, ∑ t ∈ range 26, negRead μ s t ^ 2 / negWeight s)
      ≤ Minus.shortPrice V := by
  apply le_trans _ (Minus.short hv hM)
  rw [show (0.41:ℝ)^2 / 0.095 = (1 / 0.095) * 0.41^2 by norm_num, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [mul_sum]
  apply sum_le_sum
  intro s hs
  have h := (mem_Ico.mp hs).1
  rw [mul_sum]
  exact sum_le_sum fun t _ => row_square hc (by omega) t

theorem negLinear (hc : Calibrated prior μ) (hv : Minus.Decreasing V)
    {c : ℕ → ℝ} (ha : Antitone c) (hn : ∀ k, 0 ≤ c k)
    (hcap : ∀ n, ∑ k ∈ range n, V k ≤ 4.3) {M N : ℕ} (hM : 200 ≤ M) (hN : 121 ≤ N) :
    (∑ s ∈ Ico 2 M, ∑ t ∈ Ico 26 N, 2 * c (t+1)^2 * negRead μ s t / negWeight s)
      ≤ Minus.longPrice V c :=
  (sum_le_sum fun _ hs => sum_le_sum fun t _ =>
    row_linear hc (mem_Ico.mp hs).1 t c).trans (Minus.long hv ha hn hcap hM hN)

#print axioms negRead_nonneg
#print axioms negRead_upper
#print axioms negSquare
#print axioms negLinear
end Response.SATSign.Middle.NorthFinite.Arms
