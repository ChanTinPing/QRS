module

public import ERMixStarAlloc
public import ERMixStarE
@[expose] public section

/-! Prior denominator and deterministic bounds on the allocation. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} (hk : 2 ≤ k) (G : Chart.Grid k) (d : ℝ)

theorem Z_unit (s : Sample G) : Z G s ∈ Set.Icc (0:ℝ) 1 := channel_z_mem _

include hk in
theorem A₀_floor (s : Sample G) : (1/2:ℝ)^s.1 ≤ A₀ G s := by
  have kp : (2:ℝ) ≤ k := by exact_mod_cast hk
  have h (z) : 1/2 ≤ 1-p G z := by
    have b := (p_unit G z).2.trans (one_div_le_one_div_of_le (by norm_num) kp)
    linarith
  have e := prod_le_prod₀ (s:=univ) (fun _ _ => (by norm_num : (0:ℝ) ≤ 1/2)) (fun i _ => h (s.2 i))
  simpa only [prod_const,card_univ,Fintype.card_fin,A₀,product] using e

include hk in
theorem A₀_pos (s : Sample G) : 0 < A₀ G s := (pow_pos (by norm_num) _).trans_le (A₀_floor hk G s)

theorem Z₀_floor (s : Sample G) : (1/2:ℝ)^s.1 ≤ Z₀ hk G s := by
  let a : Fin k := ⟨0,by omega⟩
  refine (A₀_floor hk G s).trans ?_
  rw [← A₀_eq hk G a]
  apply Channel.mono
  intro w
  by_cases ha : a ∈ w
  · simp [ha,ER.live,(card_pos.mpr ⟨a,ha⟩).ne']
  simp only [ha,ite_false,ER.live]
  split <;> norm_num

theorem Z₀_pos (s : Sample G) : 0 < Z₀ hk G s := (pow_pos (by norm_num) _).trans_le (Z₀_floor hk G s)

theorem Z₀_le_one (s : Sample G) : Z₀ hk G s ≤ 1 := (channel_z_mem _).2

theorem missing₀ (s : Sample G) : missingSum (priors hk G s) = (k:ℝ) * A₀ G s := by
  simp only [missingSum,A₀_eq hk G,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem Z₀_le (s : Sample G) : Z₀ hk G s ≤ (k:ℝ)*A₀ G s := by
  rw [← missing₀ hk G s,missingSum_eq]
  apply Channel.mono
  intro w
  unfold ER.live
  split
  · positivity
  rename_i hn
  exact_mod_cast Nat.one_le_of_lt (Nat.pos_of_ne_zero hn)

theorem Z₀_inv (s : Sample G) : (Z₀ hk G s)⁻¹ ≤ 1 + 1/((k:ℝ)*A₀ G s) := by
  have p := A₀_pos hk G s
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h := Z_missing_lower (priors hk G s)
  rw [missing₀] at h
  exact (inv_anti₀ (by positivity) h).trans_eq (by field_simp; ring)

theorem T_nonneg (s : Sample G) : 0 ≤ T hk G s :=
  div_nonneg (Z_unit G s).1 (Z₀_pos hk G s).le

theorem Ta_nonneg (a : Fin k) (s : Sample G) : 0 ≤ Ta hk G a s :=
  div_nonneg (X_nonneg G a s) (Z₀_pos hk G s).le

theorem TG_nonneg (B : Finset (Fin k)) (s : Sample G) : 0 ≤ TG hk G B s :=
  sum_nonneg fun a _ => Ta_nonneg hk G a s

theorem Ta_le_T (a : Fin k) (s : Sample G) : Ta hk G a s ≤ T hk G s := by
  rw [← Ta_sum]
  exact single_le_sum (f:=fun b => Ta hk G b s) (fun b _ => Ta_nonneg hk G b s) (mem_univ a)

theorem Ta_le (a : Fin k) (s : Sample G) : Ta hk G a s ≤ L G a s / k + A G a s := by
  unfold Ta L
  rw [div_eq_mul_inv]
  refine (mul_le_mul (X_le G a s) (Z₀_inv hk G s) (inv_nonneg.mpr (Z₀_pos hk G s).le)
    (A_unit G a s).1).trans_eq ?_
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem T_le (s : Sample G) : T hk G s ≤ (2:ℝ)^s.1 := by
  unfold T
  rw [div_eq_mul_inv]
  apply (mul_le_of_le_one_left (inv_nonneg.mpr (Z₀_pos hk G s).le) (Z_unit G s).2).trans
  simpa only [one_div,inv_pow,inv_inv] using inv_anti₀ (by positivity) (Z₀_floor hk G s)

#print axioms Ta_le
end Response.ERLower.Mixed
