module

public import Response.ER.Prescribed
@[expose] public section
open Real Finset
noncomputable section
namespace Response.ER.Delay
open Probe
variable {V C : Type} [Fintype V] [DecidableEq V] [Nontrivial V]

omit [DecidableEq V] [Nontrivial V] in
theorem chance_nonneg : 0 ≤ chance V := by unfold chance; positivity

omit [DecidableEq V] in
theorem inflation {B : ℝ} {M : ℕ} (h : (M:ℝ) ≤ B * Fintype.card V) :
    (1 + chance V)^M ≤ exp (2*B) ∧ ∀ u ≤ M, 1 ≤ exp (2*B) * rho V ^ u := by
  have h1 := size (V := V)
  have h2 : 2 ≤ (Fintype.card V:ℝ) := by exact_mod_cast Fintype.one_lt_card (α := V)
  have hp := chance_nonneg (V := V)
  have hv : (1 + chance V)^M ≤ exp (2*B) := by
    apply (pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (chance V)] :
      1 + chance V ≤ exp (chance V)) M).trans
    rw [← exp_natCast_mul,exp_le_exp,chance,← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  refine ⟨hv,fun u hu => ?_⟩
  have hr := rho_pos (V := V)
  have hh : 1 ≤ (1+chance V)*rho V := by
    rw [chance,rho]
    field_simp
    nlinarith
  apply le_trans (one_le_pow₀ (n := u) hh)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by linarith : 1 ≤ 1 + chance V) hu).trans hv)
    (by positivity)

def root (u : ℕ) := (u:ℝ) ^ ((1:ℝ)/480)
def good (B : ℝ) (u : ℕ) :=
  18 ≤ root u ∧ log (4*u) ≤ root u ∧ exp (2*B) * exp (-root u) ≤ 1/2

open scoped Classical in
def cost (B : ℝ) (u : ℕ) :=
  if good B u then 4 * exp (2*B) * ((root u)^498)⁻¹ + exp (-(root u)*log 2) else 1

open scoped Classical in
def small (B : ℝ) (u : ℕ) :=
  if good B u then exp (2*B) * exp (-root u) else 0

theorem cost_pos (B : ℝ) (u : ℕ) : 0 ≤ cost B u := by
  unfold cost; split <;> positivity
theorem small_pos (B : ℝ) (u : ℕ) : 0 ≤ small B u := by
  unfold small; split <;> positivity
theorem small_le (B : ℝ) (u : ℕ) : small B u ≤ 1/2 := by
  unfold small
  split
  · rename_i h; exact h.2.2
  · norm_num

theorem root_power (u : ℕ) : (u:ℝ) = root u ^ 480 := by
  rw [root,← Real.rpow_mul_natCast (by positivity)]
  norm_num

theorem lost_le (C : Type) (v : V) (j k : ℕ) (G : Graph V) :
    (((star v).L : Op _)^k) (lost C j) G ≤ 1 :=
  H_le _ _ (fun G => (lost_bit C j G).2) k G

variable [Fintype C] [DecidableEq C]
theorem query_bound (T : Finset C) (hc : T.card = 3) {B : ℝ} {M : ℕ}
    (hM : (M:ℝ) ≤ B * Fintype.card V) (v : V) (j : ℕ) :
    Controlled (skip v) (live C v j) ∅ (Split.failed (draw V) ∅ (lost C j)) M
      (chance V) (cost B) (fun u => 2*small B u) := by
  apply (decomposition v).query (clear v) (stay v) _ _ ∅ (by simp [clear])
    _ _ (cost_pos B) (small_pos B) (small_le B) (live_step _ _)
    (by intro G; unfold live; split <;> simp) (lost_le _ _ _)
    (fun k u => product v (agree v (base_stable v j) u).2 (lost C j) k)
  intro u hu k hk G hG hs
  have hl := lost_le C v j k G
  have h2 : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
  unfold cost
  split
  · rename_i h
    rw [small,ite_eq_left h] at hs
    by_cases hk' : (k:ℝ) ≤ root u
    · have he := prescribed T hc v hG j k u h.1 (root_power u) h.2.1 hk' (by
        calc
          _ ≤ (exp (2*B) * rho V ^ u) * exp (-root u) :=
            le_mul_of_one_le_left (by positivity) ((inflation hM).2 u hu)
          _ ≤ _ := by rw [mul_right_comm,mul_comm _ (rho V ^ u)]
                      exact mul_le_mul_of_nonneg_left hs (pow_nonneg rho_pos.le _))
      apply le_trans _ (le_mul_of_one_le_left (by positivity) h2)
      apply le_trans _ (le_add_of_nonneg_right (exp_pos _).le)
      have h0 : 0 ≤ (((star v).L : Op _)^k) (lost C j) G :=
        H_nonneg _ _ (fun G => (lost_bit C j G).1) k G
      exact (le_mul_of_one_le_left h0 ((inflation hM).2 k hk)).trans (by
        rw [mul_assoc,mul_comm 4,mul_assoc]; exact mul_le_mul_of_nonneg_left he (by positivity))
    apply hl.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 2),← exp_natCast_mul,exp_log (by norm_num),← exp_add]
    exact Real.one_le_exp_iff.mpr (by nlinarith [Real.log_pos (by norm_num : (1:ℝ) < 2)])
  · simpa using hl.trans h2
end Response.ER.Delay
