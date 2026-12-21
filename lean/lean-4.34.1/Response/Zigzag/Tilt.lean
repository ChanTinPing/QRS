module

public import Response.Zigzag.Factor
@[expose] public section
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Tilt

def d (i : ℕ) : ℝ := i.factorial * (2:ℝ)^(i.choose 2)
def monomial (y : ℝ) (i : ℕ) := exp (i*y) / d i
def Z (b : ℕ) (y : ℝ) := ∑ i ∈ Ico 1 b, monomial y i
def p (b : ℕ) (y : ℝ) (i : ℕ) := monomial y i / Z b y
def gap (b : ℕ) (y : ℝ) := ∑ i ∈ Ico 1 b, (b-(i:ℝ))*p b y i
def critical (b : ℕ) (x j y : ℝ) := ∑ i ∈ Ico 1 b, i * p b y i = x / j
def free (b : ℕ) (x j y : ℝ) := j * log (Z b y) - x*y
def g (x : ℝ) := x*log x-x
def logWeight (b : ℕ) (x j y : ℝ) := g x - g j + free b x j y

variable {b : ℕ} {y : ℝ}
theorem d_pos (i : ℕ) : 0 < d i := by
  have := Nat.factorial_pos i
  unfold d; positivity

theorem pos (y : ℝ) (i : ℕ) : 0 < monomial y i := div_pos (exp_pos _) (d_pos i)

theorem z_pos (hb : 2 ≤ b) (y : ℝ) : 0 < Z b y :=
  sum_pos (fun i _ => pos y i) ⟨1,mem_Ico.mpr ⟨le_rfl,hb⟩⟩

theorem p_pos (hb : 2 ≤ b) (y : ℝ) (i : ℕ) : 0 < p b y i :=
  div_pos (pos y i) (z_pos hb y)

theorem total (hb : 2 ≤ b) (y : ℝ) : ∑ i ∈ Ico 1 b, p b y i = 1 := by
  simp only [p,← sum_div]
  exact div_self (z_pos hb y).ne'

theorem gap_eq (hb : 2 ≤ b) {x j : ℝ} (h : critical b x j y) :
    gap b y = b - x/j := by
  unfold gap
  simp only [sub_mul,sum_sub_distrib,← mul_sum,total hb,mul_one]
  exact congrArg ((b:ℝ)-·) h

theorem ratio (b i : ℕ) (y : ℝ) :
    p b y (i+1) * ((i+1:ℝ) * (2:ℝ)^i) = p b y i * exp y := by
  unfold p monomial d
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.choose_succ_succ' i 1,Nat.choose_one_right,pow_add]
  push_cast
  rw [add_mul,one_mul,exp_add]
  have h : (i:ℝ)+1 ≠ 0 := by positivity
  simp only [div_eq_mul_inv,mul_inv_rev]
  field_simp

theorem high (hb : 50 ≤ b) (hg : gap b y ≤ 12) :
    ∃ i ∈ Ico (b-24) b, 1/48 ≤ p b y i := by
  have h2 : 2 ≤ b := by omega
  have hn : (Ico (b-24) b).Nonempty := ⟨b-24,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  by_contra! hh
  have ht := sum_lt_sum_of_nonempty hn hh
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico,show b-(b-24)=24 by omega] at ht
  have he : ∑ i ∈ Ico (b-24) b, p b y i < 1/2 := by norm_num at ht; linarith
  have h1 := total h2 y
  rw [← sum_Ico_consecutive (p b y) (show 1 ≤ b-24 by omega) (show b-24 ≤ b by omega)] at h1
  have hu : 24 * ∑ i ∈ Ico 1 (b-24), p b y i ≤ gap b y := by
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
      (show Ico 1 (b-24) ⊆ Ico 1 b by intro i hi; simp at hi ⊢; omega)
      (f := fun i : ℕ => (b-(i:ℝ))*p b y i) ?_)
    · intro i hi
      have hv : (24:ℝ) + i ≤ b := by exact_mod_cast (show 24+i ≤ b by simp at hi; omega)
      exact mul_le_mul_of_nonneg_right (by linarith) (p_pos h2 y i).le
    intro i hi _
    have hv : (i:ℝ) ≤ b := by exact_mod_cast (mem_Ico.mp hi).2.le
    exact mul_nonneg (by linarith) (p_pos h2 y i).le
  linarith
def beta : ℝ := (96 * 2^24 : ℝ)⁻¹
def floorPrice := beta^24 / 48

theorem beta_pos : 0 < beta := by unfold beta; positivity
theorem floor_pos : 0 < floorPrice := by unfold floorPrice; have := beta_pos; positivity

theorem promote {b i : ℕ} {y : ℝ} (hb : 50 ≤ b) (hi : i ∈ Ico (b-24) b)
    (hp : 1/48 ≤ p b y i) (j : ℕ) (hj : j < b) :
    beta * p b y j ≤ p b y (j+1) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  have h : 2 ≤ b := by omega
  have h1 : p b y (i-1) ≤ 1 := by
    rw [← total h y]
    exact single_le_sum (fun k _ => (p_pos h y k).le) (mem_Ico.mpr ⟨by omega,by omega⟩)
  have he := ratio b (i-1) y
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i),Nat.cast_sub (by omega : 1 ≤ i),
    Nat.cast_one,sub_add_cancel] at he
  have h2 : (1/48:ℝ) * (i * (2:ℝ)^(i-1)) ≤ exp y := by
    apply (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ i * (2:ℝ)^(i-1))).trans
    rw [he]
    exact mul_le_of_le_one_left (exp_pos y).le h1
  have h3 : (j+1:ℝ) * 2^j ≤ (2*i:ℝ) * (2^(i-1) * 2^24) := by
    have hv : (j+1:ℝ) ≤ 2*i := by exact_mod_cast (show j+1 ≤ 2*i by omega)
    rw [← pow_add]
    exact mul_le_mul hv (pow_le_pow_right₀ (by norm_num)
      (by omega : j ≤ i-1+24)) (by positivity) (by positivity)
  have h4 : beta * ((j+1:ℝ)*2^j) ≤ exp y := by
    apply le_trans _ h2
    unfold beta
    linarith
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (j+1:ℝ)*2^j)
  rw [ratio,mul_comm beta,mul_assoc]
  exact mul_le_mul_of_nonneg_left h4 (p_pos h y j).le

theorem lower {b : ℕ} {y : ℝ} (hb : 50 ≤ b) (hg : gap b y ≤ 12) :
    floorPrice ≤ p b y b := by
  obtain ⟨i,hi,hp⟩ := high hb hg
  have he (k : ℕ) (hk : i+k ≤ b) : beta^k * (1/48) ≤ p b y (i+k) := by
    induction k with
    | zero => simpa using hp
    | succ k ih =>
      rw [pow_succ',mul_assoc,← Nat.add_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) beta_pos.le).trans
        (promote hb hi hp _ (by omega))
  have hl := mem_Ico.mp hi
  have ht := he (b-i) (by omega)
  rw [Nat.add_sub_of_le hl.2.le] at ht
  unfold floorPrice
  rw [div_eq_mul_one_div]
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one beta_pos.le
    (by norm_num [beta]) (by omega : b-i ≤ 24)) (by norm_num)) ht
end Response.Zigzag.Tilt

