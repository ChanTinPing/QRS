module

public import ERMixLowScale
public import ERMixStarCal
@[expose] public section

/-! Block moments. The random error of the allocation will be
controlled using only the aggregate first-absence process. -/
noncomputable section
namespace Response.ERLower.Mixed
open Finset Response.ER QRSColour Response.ER.Probe
open scoped Classical

variable {k : ℕ} {d : ℝ} (G : Chart.Grid k)
open Real
namespace Low
variable (h : Scale k d) (B : Finset (Fin k))

def frac := (B.card:ℝ)/k
def Q := ∑ a ∈ B, ∑ b ∈ B, cov G a b ^ 2
def R (s : Sample G) := ∑ a ∈ B, L G a s / k
def miss (s : Sample G) := ∑ a ∈ B, A G a s
def V (d : ℝ) (f : Sample G → ℝ) := E G d (fun s => (f s - frac B)^2)

theorem Q_nn : 0 ≤ Q G B := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem frac_nn : 0 ≤ frac B := by unfold frac; positivity

theorem ok_R : OK G (R G B) := OK.sum B (u:=fun a s => L G a s / k) fun a _ => (ok_L G a).div _

theorem ok_miss : OK G (miss G B) := OK.sum B fun a _ => ok_A G a

theorem miss_nn (s : Sample G) : 0 ≤ miss G B s := sum_nonneg fun a _ => (A_unit G a s).1

include h

theorem frac_le : frac B ≤ 1 :=
  (div_le_one h.kp).mpr (by exact_mod_cast B.card_le_univ.trans_eq (Fintype.card_fin k))

theorem frac_compl : (Bᶜ.card:ℝ) = k*(1-frac B) := by
  rw [card_compl,Fintype.card_fin,Nat.cast_sub (B.card_le_univ.trans_eq (Fintype.card_fin k)),
    frac,mul_sub,mul_one,mul_div_cancel₀ _ h.kp.ne']

theorem R_nn (s : Sample G) : 0 ≤ R G B s :=
  sum_nonneg fun a _ => div_nonneg (div_nonneg (A_unit G a s).1 (A₀_pos h.hk G s).le) h.kp.le

theorem E_TG : E G d (TG h.hk G B) = frac B := by
  unfold TG
  rw [E_sum h.pos.le B (fun a _ => ok_Ta h.hk G a)]
  simp only [E_Ta h.hk G h.pos.le,sum_const,nsmul_eq_mul,frac]
  ring

theorem TG_le (s : Sample G) : TG h.hk G B s ≤ R G B s + miss G B s := by
  unfold TG R miss
  rw [← sum_add_distrib]
  exact sum_le_sum fun a _ => Ta_le h.hk G a s

omit h in
theorem X_floor (a : Fin k) (s : Sample G) : A G a s * (1-miss G univ s) ≤ X G a s := by
  have hh : A G a s - X G a s ≤ A G a s * miss G univ s := by
    refine (X_error G a s).trans ?_
    rw [miss,mul_sum]
    exact (sum_le_sum (fun b hb => AA_le G a b (mem_erase.mp hb).1.symm s)).trans
      (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun b _ _ =>
        mul_nonneg (A_unit G a s).1 (A_unit G b s).1)
  linarith

theorem TG_floor (s : Sample G) : R G B s * (1-miss G univ s) ≤ TG h.hk G B s := by
  unfold R TG
  rw [sum_mul]
  apply sum_le_sum
  intro a _
  rw [L,div_div,div_mul_eq_mul_div]
  have ha := A₀_pos h.hk G s
  have kp := h.kp
  refine (div_le_div_of_nonneg_right (X_floor G a s) (by positivity)).trans ?_
  rw [mul_comm]
  exact div_le_div_of_nonneg_left (X_nonneg G a s) (Z₀_pos h.hk G s) (Z₀_le h.hk G s)

theorem TG_dist (s : Sample G) :
    (TG h.hk G B s - frac B)^2 ≤
      2*(R G B s - frac B)^2 + 2*miss G univ s ^ 2 := by
  have ub := (TG_le G h B s).trans (add_le_add le_rfl
    (show miss G B s ≤ miss G univ s from
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun a _ _ => (A_unit G a s).1))
  have lb := TG_floor G h B s
  have nn := miss_nn G univ s
  have hb := frac_le h B
  have hT := TG_nonneg h.hk G B s
  let x := R G B s - frac B
  let y := miss G univ s
  have lo : frac B - TG h.hk G B s ≤ |x| + y := by
    by_cases hy : 1 ≤ y
    · linarith [abs_nonneg x]
    have hr : frac B - |x| ≤ R G B s := by dsimp [x]; linarith [neg_le_abs (R G B s - frac B)]
    have hm := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr (le_of_not_ge hy))
    unfold y at *
    nlinarith only [hm,lb,mul_le_mul_of_nonneg_right hb nn,mul_nonneg (abs_nonneg x) nn]
  have up : TG h.hk G B s - frac B ≤ |x| + y := by
    change _ ≤ |R G B s - frac B| + miss G univ s
    linarith [le_abs_self (R G B s - frac B)]
  have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,up⟩) 2
  rw [sq_abs] at hh
  change _ ≤ 2*x^2 + 2*y^2
  nlinarith only [hh,sq_nonneg (|x|-y),sq_abs x]

#print axioms TG_dist

end Low
end Response.ERLower.Mixed
