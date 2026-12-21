module

public import Response.ERLower.LowScoreMean
public import Response.ERLower.MissingState
@[expose] public section

/-! Numerical margins in the one-colour low-information mean estimate.
The final statements only need some fixed sufficiently large k. -/
open Finset Real Response.ER Response.ER.Probe
open scoped Classical BigOperators
noncomputable section
namespace Response.ERLower
open Response.ER.Channel
variable {X : Type} [Fintype X] {k n : ℕ}

theorem low_single_mean (μ : Probe.Law X) (Q : X → Letter k) (a : Fin k)
    (hk : 2 ≤ k) (hL : 0 < log k) (hn : (n:ℝ) ≤ 2.001*(k:ℝ)*log k)
    (hp : avg μ (fun x => (Q x).p a) ≤ 1/(k:ℝ))
    (hσ : avg μ (fun x => ((Q x).p a)^2) ≤ 0.0001/(k:ℝ)) :
    0.004*exp (-0.002*log k) ≤
      avg (iid μ (Fin n)) (fun p => missedScore (2.02*log k) (Q ∘ p) a) := by
  let x : ℝ := k
  let L : ℝ := log x
  let T : ℝ := 2.02*L
  let α := probOf μ (fun z => (Q z).p a ≤ 1/2)
  have hx2 : 2 ≤ x := by change (2:ℝ) ≤ (k:ℝ); exact_mod_cast hk
  have hx : 0 < x := by linarith
  have Lpos : 0 < L := hL
  have Tpos : 0 < T := by positivity
  have hα : 1-0.0004/x ≤ α := by
    have hh := safe_mass_lower μ Q a hσ
    change _ ≤ α at hh
    convert hh using 1 <;> ring
  have h0 : 0.999 ≤ α := by
    have h : 0.0004/x ≤ 0.001 := (div_le_iff₀ hx).mpr (by linarith)
    linarith
  have hs : 0 < α := by linarith
  have hh := missedScore_avg (n:=n) μ Q a Tpos hp hσ hs
  change α^n * (1-(n:ℝ)*(1/x+0.0001/x)/(T*α)) ≤ _ at hh
  have hcut : 0.004 ≤ 1-(n:ℝ)*(1/x+0.0001/x)/(T*α) := by
    have h₁ : (n:ℝ)*(1/x+0.0001/x) ≤ 2.001*1.0001*L := by
      have h := mul_le_mul_of_nonneg_right hn (show 0≤1/x+0.0001/x by positivity)
      change _ ≤ 2.001*x*L*(1/x+0.0001/x) at h
      exact h.trans_eq (by field_simp; ring)
    have h₂ : 2.02*0.999*L ≤ T*α := by
      unfold T
      have h := mul_le_mul_of_nonneg_left h0 (show 0 ≤ 2.02*L by positivity)
      linarith
    have h₃ : (n:ℝ)*(1/x+0.0001/x)/(T*α) ≤ 0.996 :=
      (div_le_iff₀ (mul_pos Tpos hs)).mpr (by linarith only [h₁,h₂,Lpos.le])
    linarith
  have hLog : -0.000401/x ≤ log α := by
    have hh := one_sub_inv_le_log_of_pos hs
    have hInv : α⁻¹ ≤ 1+0.000401/x := by
      rw [inv_le_iff_one_le_mul₀ hs]
      have he := mul_le_mul_of_nonneg_left hα (show 0 ≤ 1+0.000401/x by positivity)
      have hprod : 1 ≤ (1+0.000401/x)*(1-0.0004/x) := by
        field_simp
        nlinarith only [hx2]
      exact hprod.trans he
    rw [neg_div]
    linarith
  have hExp : exp (-0.002*L) ≤ α^n := by
    rw [← exp_log hs,← exp_natCast_mul]
    apply exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hLog (Nat.cast_nonneg n)
    rw [neg_div,mul_neg] at h
    have g := mul_le_mul_of_nonneg_right hn (show 0 ≤ 0.000401/x by positivity)
    change _ ≤ (2.001*x*L)*(0.000401/x) at g
    have ge : (2.001*x*L)*(0.000401/x) = 2.001*0.000401*L := by field_simp
    rw [ge] at g
    linarith only [h,g,Lpos.le]
  calc
    _ ≤ 0.004*α^n := mul_le_mul_of_nonneg_left hExp (by norm_num)
    _ = α^n*0.004 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hcut (pow_nonneg hs.le n)).trans hh

theorem low_total_mean (μ : Probe.Law X) (Q : X → Letter k)
    (hk : 2 ≤ k) (hL : 0 < log k) (hn : (n:ℝ) ≤ 2.001*(k:ℝ)*log k)
    (hp : ∀ a,avg μ (fun x => (Q x).p a) ≤ 1/(k:ℝ))
    (hσ : ∀ a,avg μ (fun x => ((Q x).p a)^2) ≤ 0.0001/(k:ℝ)) :
    0.004*exp (0.998*log k) ≤
      avg (iid μ (Fin n)) (fun p => readScore (2.02*log k) (Q ∘ p)) := by
  unfold readScore
  have h := sum_le_sum (s:=univ) (fun a _ => low_single_mean (n:=n) μ Q a hk hL hn (hp a) (hσ a))
  have h1 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h2 : (∑ _ : Fin k,0.004*exp (-0.002*log k)) = 0.004*exp (0.998*log k) := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [show 0.998*log k = log k + (-0.002*log k) by ring,exp_add,exp_log h1]
    ring
  rw [h2,← avg_finite_sum] at h
  exact h

end Response.ERLower

#print axioms Response.ERLower.low_total_mean
