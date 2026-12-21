module

public import ZigzagProfileRoom
@[expose] public section

/-! The entropy price of replacing the smooth histogram by the rounded
one. Only the penultimate size can exceed its smooth multiplicity. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.Profile
open Tilt
variable {b k x i : ℕ} {y : ℝ} {f : ℕ → ℕ}

theorem kl_entry {m : ℕ} {a D : ℝ} (ha : 0 < a) (hD : 0 ≤ D)
    (hm : (m:ℝ) ≤ a ∨ ((m:ℝ) ≤ a+D ∧ D ≤ a)) :
    (m:ℝ) * (log m - log a) ≤ 2*D := by
  by_cases hz : m = 0
  · simp only [hz,Nat.cast_zero,zero_mul]; positivity
  have hp : (0:ℝ) < m := by positivity
  rcases hm with h|⟨h,h'⟩
  · exact (mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr (log_le_log hp h))).trans
      (by positivity)
  have he := log_le_sub_one_of_pos (div_pos hp ha)
  rw [log_div hp.ne' ha.ne'] at he
  have hq : (m:ℝ)/a - 1 ≤ D/a := by
    rw [sub_le_iff_le_add,div_le_iff₀ ha,add_mul,div_mul_cancel₀ _ ha.ne']
    linarith
  calc
    _ ≤ (m:ℝ)*(D/a) := mul_le_mul_of_nonneg_left (he.trans hq) hp.le
    _ ≤ (2*a)*(D/a) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by field_simp

def penalty (b k : ℕ) := 1 + log k + 2*(b:ℝ)^2

theorem shape_charge (hb : 50 ≤ b) (hk : 1 ≤ k) (h : Shape b x k y f)
    (hr : (b:ℝ)^2 ≤ k*p b y (b-2)) (hi : i ∈ Ico 1 b) :
    log ((f i).factorial:ℝ) + f i * log (d i) ≤
      f i * (log k - 1 - log (Z b y)) + (i:ℝ)*f i*y + penalty b k := by
  have h2 : 2 ≤ b := by omega
  have hm : f i ≤ k := (single_le_sum (f:=f) (fun j _ => Nat.zero_le _) hi).trans_eq h.classes
  have hp : 0 < (k:ℝ) * p b y i := mul_pos (by positivity) (p_pos h2 y i)
  have hu : (f i:ℝ) ≤ k*p b y i ∨
      ((f i:ℝ) ≤ k*p b y i + (b:ℝ)^2 ∧ (b:ℝ)^2 ≤ k*p b y i) := by
    have := mem_Ico.mp hi
    by_cases hs : i < b-2
    · exact Or.inl (h.small _ (mem_Ico.mpr ⟨this.1,hs⟩)).1
    rcases (show i=b-2 ∨ i=b-1 by omega) with rfl|rfl
    · exact Or.inr ⟨h.second.2,hr⟩
    exact Or.inl h.top.2
  have hkl := kl_entry hp (by positivity) hu
  rw [log_mul (by positivity) (p_pos h2 y i).ne',p,log_div (pos y i).ne' (z_pos h2 y).ne',
    monomial,log_div (exp_pos _).ne' (d_pos i).ne',log_exp] at hkl
  have hs : log ((f i).factorial:ℝ) - f i * log (f i) + f i ≤ 1+log k := by
    by_cases he : f i = 0
    · simp only [he,Nat.factorial_zero,Nat.cast_one,log_one,Nat.cast_zero,zero_mul,sub_zero,add_zero]
      exact add_nonneg zero_le_one (log_nonneg (by exact_mod_cast hk))
    exact (factorial_error (show 1 ≤ f i by omega)).2.trans
      (add_le_add_right (log_le_log (by positivity) (by exact_mod_cast hm)) _)
  unfold penalty
  linarith only [hs,hkl]

def logMass (b x : ℕ) (f : ℕ → ℕ) :=
  log (x.factorial:ℝ) - ∑ i ∈ Ico 1 b, (log ((f i).factorial:ℝ) + f i * log (d i))

theorem shape_mass (hb : 50 ≤ b) (hk : 1 ≤ k) (hx : 1 ≤ x)
    (h : Shape b x k y f) (hr : (b:ℝ)^2 ≤ k*p b y (b-2)) :
    logWeight b x k y - (b:ℝ)*penalty b k ≤ logMass b x f := by
  have hs := sum_le_sum (fun i hi => shape_charge hb hk h hr (i:=i) hi)
  have hc : ∑ i ∈ Ico 1 b, (f i:ℝ) = k := by exact_mod_cast h.classes
  have ht : ∑ i ∈ Ico 1 b, (i:ℝ)*f i = x := by exact_mod_cast h.sites
  conv_rhs at hs => rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,hc,ht,sum_const,
    nsmul_eq_mul,Nat.card_Ico]
  have hn : 0 ≤ penalty b k := by
    unfold penalty
    have := log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast hk)
    positivity
  have hd := mul_le_mul_of_nonneg_right (show ((b-1:ℕ):ℝ) ≤ b by
    exact_mod_cast Nat.sub_le _ _) hn
  unfold logMass logWeight Tilt.g free
  linarith only [hs,hd,(factorial_error hx).1]

#print axioms shape_mass
end Response.Zigzag.Replica.Profile
