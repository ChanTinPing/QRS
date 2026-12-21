module

public import Response.Regular.SelfCycle
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.SelfClass

variable {W V Ω : Type} [DecidableEq W] [Fintype V] {U : Finset W} {t : Finset Ω}
    {r : Ω → W → W} (D : SelfClass U t r) (src : W → V) (R : W → W → Prop)

include D in
theorem cycle_mean {w : W → ℝ} (pos : ∀ i, 1 ≤ w i) (light : Light src R U w)
    {k d : ℝ} (hw : ∀ i, w i ≤ k) (nk : 0 ≤ k) (nd : 0 ≤ d)
    (deg : ∀ v, ((sockets src U v).card:ℝ) ≤ d) :
    (∑ ω ∈ t, ((cyclic src R U (r ω)).card:ℝ)) ≤ k * (4*d+4) * t.card := by
  rcases U.eq_empty_or_nonempty with z|hn
  · simp [cyclic,z]; positivity
  have hp : 0 < (U.card:ℝ) := by exact_mod_cast card_pos.mpr hn
  let a := 2*d/U.card
  let L := U.card/4
  have na : 0 ≤ a := by unfold a; positivity
  have small (i : W) : ((sockets src U (src i)).card:ℝ) ≤ U.card/2*a := by
    refine (deg _).trans_eq ?_
    unfold a
    field_simp
  have e (i) (hi : i ∈ U) := D.target_bound src R pos light na _ (small i) (Subset.rfl) L
    (by unfold L; omega) i hi
  have t1 : (U.card:ℝ)*hitCap a L ≤ 4*d+4 := by
    have z : (U.card:ℝ) ≤ 4*((L:ℝ)+1) := by
      exact_mod_cast (show U.card ≤ 4*(L+1) by unfold L; omega)
    have u : (L:ℝ)+1 ≤ 2^L := by exact_mod_cast (Nat.lt_two_pow_self (n:=L))
    rw [hitCap,mul_add,one_div,inv_pow,← div_eq_mul_inv]
    refine add_le_add (le_of_eq ?_) ((div_le_iff₀ (by positivity)).mpr (by linarith))
    unfold a
    field_simp
    ring
  have e' (q : W → W) : ((cyclic src R U q).card:ℝ) =
      ∑ i ∈ U, hit (src i) (branch src R U q i) := by
    simp only [cyclic,hit,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  simp only [e']
  rw [sum_comm]
  have z := sum_le_sum (s:=U) fun i hi => (e i hi).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw i)
      (by unfold hitCap; positivity)) (Nat.cast_nonneg _))
  rw [sum_const,nsmul_eq_mul] at z
  exact z.trans ((le_of_eq (by ring :
    (U.card:ℝ)*(k*hitCap a L*t.card) = k*(U.card*hitCap a L)*t.card)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t1 nk) (Nat.cast_nonneg _)))

end Response.Regular.SelfClass
