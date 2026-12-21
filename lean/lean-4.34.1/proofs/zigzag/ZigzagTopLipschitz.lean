module

public import Response.Zigzag.Opt
@[expose] public section

/-! The probability of the top class is 1-Lipschitz in the target
mean. Both the top-class indicator and the size minus that indicator
are increasing. This avoids estimates for the inverse of the variance. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Tilt
variable {a b i j : ℕ} {y z : ℝ}

theorem tilt_cross (hij : i ≤ j) (hyz : y ≤ z) :
    monomial z i * monomial y j ≤ monomial y i * monomial z j := by
  unfold monomial
  rw [div_mul_div_comm,div_mul_div_comm,← exp_add,← exp_add]
  have h : (i:ℝ) ≤ j := by exact_mod_cast hij
  exact div_le_div_of_nonneg_right
    (exp_le_exp.mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hyz)]))
    (mul_pos (d_pos _) (d_pos _)).le

theorem tilt_ordered (ha : 2 ≤ a) (hyz : y ≤ z)
    {f : ℕ → ℝ} (hf : Monotone f) :
    ∑ i ∈ Ico 1 a, f i * p a y i ≤ ∑ i ∈ Ico 1 a, f i * p a z i := by
  have pt (i j : ℕ) (h : i ≤ j) :
      0 ≤ (f j - f i) * (p a y i * p a z j - p a z i * p a y j) := by
    refine mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr ?_)
    unfold p
    rw [div_mul_div_comm,div_mul_div_comm,mul_comm (Z a z)]
    exact div_le_div_of_nonneg_right (tilt_cross h hyz) (mul_pos (z_pos ha _) (z_pos ha _)).le
  have both (i j : ℕ) :
      f i * p a y i * p a z j + f j * p a y j * p a z i ≤
      f i * p a z i * p a y j + f j * p a z j * p a y i := by
    rcases le_total i j with h|h
    · linarith only [pt i j h]
    linarith only [pt j i h]
  have he := sum_le_sum (s := Ico 1 a) fun i _ =>
    sum_le_sum (s := Ico 1 a) fun j _ => both i j
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, total ha, mul_one] at he
  linarith only [he]

def atTopSize (b i : ℕ) : ℝ := if b ≤ i then 1 else 0

theorem top_mean (hb : 1 ≤ b) (y : ℝ) :
    ∑ i ∈ Ico 1 (b+1), atTopSize b i * p (b+1) y i = p (b+1) y b := by
  rw [sum_eq_single_of_mem b (mem_Ico.mpr ⟨hb,by omega⟩)]
  · simp [atTopSize]
  intro i hi hn
  have := (mem_Ico.mp hi).2
  simp [atTopSize,show ¬b ≤ i by omega]

theorem top_ordered (hb : 1 ≤ b) (hyz : y ≤ z) :
    0 ≤ p (b+1) z b - p (b+1) y b ∧
    p (b+1) z b - p (b+1) y b ≤
      (∑ i ∈ Ico 1 (b+1), (i:ℝ) * p (b+1) z i) -
       ∑ i ∈ Ico 1 (b+1), (i:ℝ) * p (b+1) y i := by
  have h : Monotone (atTopSize b) := by
    intro i j hij
    unfold atTopSize
    split_ifs <;> first | norm_num; done | omega
  have h' : Monotone (fun i : ℕ => (i:ℝ) - atTopSize b i) := by
    intro i j hij
    dsimp only [atTopSize]
    rcases hij.eq_or_lt with rfl|hlt
    · exact le_rfl
    have hs : (i:ℝ)+1 ≤ j := by exact_mod_cast hlt
    split_ifs <;> linarith only [hs]
  have hu := tilt_ordered (a:=b+1) (by omega) hyz h
  have hv := tilt_ordered (a:=b+1) (by omega) hyz h'
  simp only [sub_mul,sum_sub_distrib,top_mean hb] at hu hv
  exact ⟨sub_nonneg.mpr hu,by linarith only [hv]⟩

theorem top_lipschitz (hb : 1 ≤ b) {x j X J : ℝ}
    (h : critical (b+1) x j y) (h' : critical (b+1) X J z) :
    |p (b+1) y b - p (b+1) z b| ≤ |x/j-X/J| := by
  unfold critical at h h'
  rw [← h,← h']
  rcases le_total y z with he|he
  · rw [abs_sub_comm,abs_sub_comm (∑ i ∈ Ico 1 (b+1), (i:ℝ) * p (b+1) y i)]
    obtain ⟨hn,hu⟩ := top_ordered hb he
    exact (abs_of_nonneg hn).le.trans (hu.trans (le_abs_self _))
  obtain ⟨hn,hu⟩ := top_ordered hb he
  exact (abs_of_nonneg hn).le.trans (hu.trans (le_abs_self _))

#print axioms top_lipschitz
end Response.Zigzag.Tilt
