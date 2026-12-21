module

public import Response.Regular.SelfHit
@[expose] public section

open Finset
open scoped Classical
noncomputable section
namespace Response.Regular.SelfClass

variable {W V : Type} [DecidableEq W] {U Q : Finset W} (src : W → V) (R : W → W → Prop)

theorem target_payment {w : W → ℝ} (pos : ∀ i, 1 ≤ w i) (light : Light src R Q w)
    (sub : U ⊆ Q) (many : Q.card + 2 ≤ 2*U.card) {i : W} (hi : i ∈ U)
    {c a : ℝ} (nc : 0 ≤ c) (na : 0 ≤ a) (v : V)
    (small : ((sockets src Q v).card:ℝ) ≤ Q.card/2*a) :
    (∑ j ∈ U.erase i, (atSite v (src j) + Load src R Q w i j * c)) ≤
      ((U.card:ℝ)-1) * (w i * (a+c/2)) := by
  have t := (sum_le_sum_of_subset_of_nonneg ((erase_subset i U).trans sub)
    (fun j _ _ => load_nn src R (fun a => (zero_le_one.trans (pos a))) i j)).trans
    (light i (sub hi))
  rw [sum_add_distrib,← sum_mul]
  have z : ((Q.card:ℝ)+2) ≤ 2*U.card := by exact_mod_cast many
  have b := mul_le_mul_of_nonneg_right
    (show (Q.card:ℝ)/4 ≤ ((U.card:ℝ)-1)/2 by linarith only [z])
    (zero_le_one.trans (pos i))
  have d : (∑ j ∈ U.erase i, atSite v (src j)) ≤ ((U.card:ℝ)-1)*(w i*a) := by
    refine le_trans ?_ (mul_le_mul
      (show (Q.card:ℝ)/2 ≤ (U.card:ℝ)-1 by linarith only [z])
      (le_mul_of_one_le_left na (pos i)) na (by
        linarith only [z,Nat.cast_nonneg (α:=ℝ) Q.card]))
    refine le_trans ?_ small
    have e : (∑ j ∈ Q, atSite v (src j)) = ((sockets src Q v).card:ℝ) := by
      simp only [atSite,eq_comm (a:=v),← sum_filter,sum_const,nsmul_eq_mul,mul_one,sockets]
    rw [← e]
    exact sum_le_sum_of_subset_of_nonneg ((erase_subset i U).trans sub)
      (fun _ _ _ => by unfold atSite; positivity)
  linarith only [mul_le_mul_of_nonneg_right (t.trans b) nc,d]

end Response.Regular.SelfClass
