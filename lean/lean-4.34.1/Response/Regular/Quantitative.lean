module

public import Response.Regular.LossError
@[expose] public section

open Real Filter
noncomputable section
namespace Response.Regular

theorem Z_positive {k d : ℕ} {p : ℝ} (hk : 1 ≤ k) (hp : 0 ≤ p)
    (hl : p < 1) (cap : k*p ≤ 1) : 0 < Z p k d := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      clear ih
      induction d with
      | zero => norm_num [Z,hit]
      | succ d h =>
        rw [evolves_Z p 0 d]
        simp only [Nat.cast_zero,zero_add,one_mul,Z,hit,sub_self,mul_zero,add_zero] at h ⊢
        exact mul_pos (sub_pos.mpr hl) h
    | succ k =>
      rw [Nat.cast_succ] at cap
      have l := gap_Z hp (k+1) d cap
      exact (ih (by omega) (by nlinarith)).trans_le (sub_nonneg.mp l)

theorem quantitative_rate {k d : ℕ} {p C : ℝ} (hk : 6 ≤ (k:ℝ))
    (hp : 0 ≤ p) (cap : k*p ≤ 1) (wild : k*(1-k*p) ≤ 2) (hc : 0 ≤ C) (ck : C ≤ k)
    (win : |(d:ℝ)-2*k*log k| ≤ C*log k)
    (small : (12*C+120)*(log k/k) ≤ 1/20) :
    |k*warningRate k d p - (deficit k d-1)/2| ≤ (49*C+507)*(log k/k) := by
  have a : 0 < (k:ℝ) := by linarith
  have l : 0 ≤ log k := log_nonneg (by linarith)
  have lg : 1/2 ≤ log k := by
    have u := one_sub_inv_le_log_of_pos a
    have v : (k:ℝ)⁻¹ ≤ 1/2 := by rw [inv_eq_one_div]; field_simp; linarith
    linarith
  have u : 1/(k:ℝ) ≤ (12*C+120)*(log k/k) := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ a.le
    nlinarith
  have s : (6*C+60)*(log k/k) ≤ 1/2 := by linarith only [small]
  have h := loss_error (d:=d) hk hp cap small u
    (fun n hn => power_error hk hn hp cap wild hc win s)
  have g : 2 ≤ (k:ℝ) := by linarith
  have z := Z_positive (d:=d) (by exact_mod_cast (show 1 ≤ (k:ℝ) by linarith))
    hp (by nlinarith) cap
  have id := rate_identity g hp cap z
  have e := annealed_error (d:=d) g
  have v := edge_correction g hp cap wild
  have d₁ : (d:ℝ)/(k:ℝ)^2 ≤ 3*(log k/k) := by
    field_simp
    linarith only [(abs_le.mp win).2,mul_le_mul_of_nonneg_right ck l]
  have d₂ : |(d:ℝ)/k-2*log k| ≤ C*(log k/k) := by
    rw [show (d:ℝ)/k-2*log k = (d-2*k*log k)/k by field_simp,abs_div,abs_of_pos a,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right win a.le
  have m := mul_le_mul_of_nonneg_left v.2 (by positivity : 0 ≤ (k:ℝ)*d/2)
  rw [show (k:ℝ)*d/2*(16/(k:ℝ)^3) = 8*((d:ℝ)/(k:ℝ)^2) by field_simp; ring] at m
  have b := mul_nonneg (show 0 ≤ (k:ℝ)*d/2 by positivity) v.1
  have f := mul_nonneg hc (div_nonneg l a.le)
  obtain ⟨e₁,e₂⟩ := abs_le.mp e
  obtain ⟨l₁,l₂⟩ := abs_le.mp h
  obtain ⟨r₁,r₂⟩ := abs_le.mp d₂
  have eq := congrArg (fun y => (k:ℝ)*y) id
  apply abs_le.mpr
  constructor <;> linarith only [e₁,e₂,l₁,l₂,r₁,r₂,eq,f,d₁,b,m,div_nonneg l a.le]

theorem uniform_rate (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ k : ℕ in atTop, ∀ d : ℕ, ∀ p : ℝ,
      |(d:ℝ)-2*k*log k| ≤ C*log k → p ∈ Set.Icc (endpoint k (3/5)) (endpoint k (2/5)) →
      |k*warningRate k d p - (deficit k d-1)/2| ≤ (49*C+507)*(log k/k) := by
  have l := (log_ratio (r:=fun k : ℕ => k) tendsto_id).const_mul (12*C+120)
  rw [mul_zero] at l
  filter_upwards [eventually_ge_atTop 6,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop C),
    l.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/20))] with k e b small
  have hk : 6 ≤ (k:ℝ) := by exact_mod_cast e
  have a : 0 < (k:ℝ) := by linarith
  have h : 0 < (k:ℝ)-1 := by linarith
  intro d p win i
  obtain ⟨lo,hi⟩ := i
  unfold endpoint at lo hi
  rw [div_le_iff₀ a] at lo
  rw [le_div_iff₀ a] at hi
  have c : 0 ≤ 2/5/((k:ℝ)-1) := by positivity
  have t : (k:ℝ)*(3/5/((k:ℝ)-1)) ≤ 2 := by field_simp; linarith
  have y : 3/5/((k:ℝ)-1) < 1 := by field_simp; linarith
  exact quantitative_rate hk (by nlinarith) (by linarith) (by nlinarith) hc b win small.le

end Response.Regular
