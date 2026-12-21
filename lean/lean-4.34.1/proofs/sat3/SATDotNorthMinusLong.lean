module

public import SATDotNorthMinusCost
public import SATDotNorthMinusMoments
@[expose] public section

/-! All entries in these three finite blocks use outward integers.
The variable s≥2 is the original moment degree, not its zero-based index. -/
-- The largest packed prior index here is 122, whose shift exponent is 36 * 121.
set_option exponentiation.threshold 4356

namespace Response.SATSign.Middle.NorthFinite.Arms
set_option maxRecDepth 12000
open Finset Minus
open Response.SATSign.DotMoment
open Response.SATModel.Boundary (prior)

def C : ℕ := 10^10
def factor (z s t : ℕ) :=
  min (41*delta z (s+t) * 2718*(t+1)) (100000*high z (s+t))
def cell (z s t : ℕ) :=
  rayUpper (t+1)^2 * factor z s t / (50*s*C^2*2718*(t+1)) + 1
def grid (z : ℕ) := intSum 2 200 (fun s => intSum 26 121 (fun t => cell z s t))
def stripCost (z : ℕ) :=
  41*high z 200*intSum 26 121 (fun t => rayUpper (t+1)^2) / (50*C^2*200) + 1
def remainder (z : ℕ) := (43*R/10+1) - intSum 0 321 (read z)
def colRaw (z : ℕ) := intSum 2 200 (fun s => high z (s+121)/s + 1) + (remainder z/200 + 1)
def colCost (z : ℕ) := 41*rayUpper 122^2*colRaw z/(50*C^2)+1
def costT (z : ℕ) := grid z + stripCost z + colCost z

noncomputable section
def priorMoment := gramOldMoment prior
variable {z : ℕ}

lemma prior_upper {k : ℕ} (hl : 1 ≤ k) (hu : k ≤ 122) :
    priorMoment k ^ 2 ≤ (rayUpper k:ℝ)^2 / (C:ℝ)^2 := by
  rw [← div_pow]
  apply pow_le_pow_left₀ (gramOldMoment_nonneg _ _)
  simpa only [C,Nat.cast_pow,Nat.cast_ofNat] using (ray_prior hl hu).2.2

lemma factor_le (hz : Valid z) {s t : ℕ} (hk : s+t < 426) :
    Minus.unit V s t * R ≤ (factor z s t:ℝ) / (100*2718*(t+1:ℝ)) := by
  have hr : (0:ℝ) < R := Nat.cast_pos.mpr (by decide)
  apply (le_div_iff₀ (by positivity)).mpr
  unfold factor Minus.unit
  rw [Nat.cast_min]
  apply le_min
  · have hn := mul_le_mul_of_nonneg_right (min_le_left (0.41 * gap V (s+t))
      (V (s+t) / (2.718 * (t+1:ℝ)))) hr.le
    refine (mul_le_mul_of_nonneg_right hn
      (by positivity : (0:ℝ) ≤ 100*2718*(t+1:ℝ))).trans ?_
    have hh := mul_le_mul_of_nonneg_right (gap_le hz hk)
      (show (0:ℝ) ≤ t+1 by positivity)
    push_cast
    linarith only [hh]
  · have hn := mul_le_mul_of_nonneg_right (min_le_right (0.41 * gap V (s+t))
      (V (s+t) / (2.718 * (t+1:ℝ)))) hr.le
    refine (mul_le_mul_of_nonneg_right hn
      (by positivity : (0:ℝ) ≤ 100*2718*(t+1:ℝ))).trans ?_
    push_cast
    calc
      _ = 100000 * (V (s+t) * R) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (upper hz hk.le) (by norm_num)

lemma cell_le (hz : Valid z) {s t : ℕ} (hs : s ∈ Ico 2 200)
    (ht : t ∈ Ico 26 121) :
    term V priorMoment s t * R ≤ cell z s t := by
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hs
  obtain ⟨_,h₄⟩ := mem_Ico.mp ht
  have hpos : 0 < s := by omega
  have hC : 0 < C := by decide
  have hcp : (0:ℝ) < C := by exact_mod_cast hC
  have hs' : (0:ℝ) < s := by exact_mod_cast hpos
  have hf := factor_le (s:=s) (t:=t) hz (by omega)
  have hp := prior_upper (k:=t+1) (by omega) (by omega)
  unfold term
  rw [div_mul_eq_mul_div,mul_assoc (2 * _)]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ 2 * priorMoment (t+1)^2)) hs'.le).trans ?_
  apply le_trans _ (upperNat (rayUpper (t+1)^2 * factor z s t)
    (by positivity : 0 < 50*s*C^2*2718*(t+1)))
  push_cast
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2)) (by positivity)) hs'.le).trans ?_
  exact le_of_eq (by field_simp; ring)

lemma grid_le (hz : Valid z) :
    (∑ s ∈ Ico 2 200, ∑ t ∈ Ico 26 121, term V priorMoment s t) * R ≤ grid z := by
  rw [grid,intSum_cast (by decide : 2 ≤ 200),sum_mul]
  apply sum_le_sum
  intro s hs
  rw [intSum_cast (by decide : 26 ≤ 121),sum_mul]
  exact sum_le_sum fun _ ht => cell_le hz hs ht

lemma strip_le (hz : Valid z) :
    0.82 * V 200 / 200 * (∑ t ∈ Ico 26 121, priorMoment (t+1)^2) * R ≤ stripCost z := by
  have hp : (∑ t ∈ Ico 26 121, priorMoment (t+1)^2) ≤
      (intSum 26 121 (fun t => rayUpper (t+1)^2):ℝ) / (C:ℝ)^2 := by
    rw [intSum_cast (by decide : 26 ≤ 121),sum_div]
    apply sum_le_sum
    intro t ht
    have ht' := (mem_Ico.mp ht).2
    rw [Nat.cast_pow]
    exact prior_upper (by omega) (by omega)
  have hu := upper hz (by decide : 200 ≤ 426)
  apply le_trans _ (upperNat (41*high z 200*intSum 26 121 (fun t => rayUpper (t+1)^2))
    (by decide : 0 < 50*C^2*200))
  push_cast
  have hh := mul_le_mul hu hp (by positivity) (by positivity)
  have hc : (0:ℝ) < C := by norm_num [C]
  field_simp at hh ⊢
  linarith only [hh]

lemma remainder_le (hz : Valid z) :
    (4.3 - ∑ j ∈ range 321, V j) * R ≤ remainder z := by
  have hn : (intSum 0 321 (read z):ℝ) ≤ (∑ j ∈ range 321, V j) * R := by
    rw [intSum_cast (by decide : 0 ≤ 321),sum_mul,range_eq_Ico]
    apply sum_le_sum
    intro j hj
    have hj' := (mem_Ico.mp hj).2
    exact lower hz (by omega)
  have he : 4.3*R ≤ ((43*R/10+1:ℕ):ℝ) := by
    have hh := upperNat (43*R) (by decide : 0 < 10)
    push_cast at hh ⊢
    linarith only [hh]
  have hp : (intSum 0 321 (read z):ℝ) ≤ ((43*R/10+1:ℕ):ℝ) := by
    exact hn.trans ((mul_le_mul_of_nonneg_right (V_cap _) (by positivity)).trans he)
  rw [remainder,Nat.cast_sub (by exact_mod_cast hp),sub_mul]
  exact sub_le_sub he hn

lemma colRaw_le (hz : Valid z) :
    ((∑ s ∈ Ico 2 200, V (s+121) / s) +
      (4.3 - ∑ j ∈ range 321, V j)/200) * R ≤ colRaw z := by
  rw [colRaw,Nat.cast_add,add_mul,intSum_cast (by decide : 2 ≤ 200),sum_mul]
  apply add_le_add
  · apply sum_le_sum
    intro s hs
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hs
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (upper hz (by omega))
      (Nat.cast_nonneg s)).trans (upperNat _ (by omega))
  · rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (remainder_le hz)
      (by norm_num : (0:ℝ) ≤ 200)).trans (by simpa only [Nat.cast_ofNat] using upperNat (remainder z) (by decide : 0 < 200))

lemma col_le (hz : Valid z) :
    0.82 * priorMoment 122^2 * ((∑ s ∈ Ico 2 200, V (s+121) / s) +
      (4.3 - ∑ j ∈ range 321, V j)/200) * R ≤ colCost z := by
  have h := colRaw_le hz
  rw [mul_assoc (0.82 * _)]
  refine (mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ 0.82 * priorMoment 122 ^2)).trans ?_
  apply le_trans _ (upperNat (41*rayUpper 122^2*colRaw z) (by decide : 0 < 50*C^2))
  push_cast
  have hp := prior_upper (by decide : 1 ≤ 122) le_rfl
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp
    (by norm_num : (0:ℝ) ≤ 0.82)) (by positivity)).trans ?_
  have hc : (0:ℝ) < C := by norm_num [C]
  exact le_of_eq (by field_simp; ring)

lemma longPrice_le (hz : Valid z) :
    longPrice V priorMoment * R ≤ costT z := by
  unfold longPrice costT
  rw [Nat.cast_add,Nat.cast_add,add_mul,add_mul]
  exact add_le_add (add_le_add (grid_le hz) (strip_le hz)) (col_le hz)

end
end Response.SATSign.Middle.NorthFinite.Arms
