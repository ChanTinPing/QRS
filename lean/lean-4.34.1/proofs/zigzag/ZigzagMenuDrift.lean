module

public import ZigzagMenuPrice
public import Response.Zigzag.Inversion
@[expose] public section

/-! A coarse deterministic bound on the corrected score at the reference
root. The cancellation in the offset costs only the quadratic term. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.MenuAnchor
open Tilt
variable {n a b : ℕ} {K e M : ℝ}

theorem offset_bound (he : 0 ≤ e) (hm : 0 ≤ M) :
    |e*M + -(1-exp (-e))*(M+e*M)| ≤ e^2*M := by
  have h₁ := mul_le_mul_of_nonneg_right (add_one_le_exp (-e)) (show 0 ≤ M+e*M by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (add_one_le_exp e) (exp_pos (-e)).le
  rw [← exp_add,add_neg_cancel,exp_zero] at h₂
  have h₃ := mul_le_mul_of_nonneg_right h₂ hm
  rw [abs_le]
  constructor
  · linarith only [h₁]
  linarith only [h₃,mul_nonneg (sq_nonneg e) hm]

theorem base_gap (hk : Bracket n a K) (G : Graph n) :
    F a K G - Root.base n a K ≤ log (1+ceiling n a)*count a G := by
  let _ : DecidableEq (Label n a) := fun _ _ => Classical.propDecidable _
  have hp := Menu.path (value (weight K)) (log (1+ceiling n a)) (Menu.insert_log hk)
    (empty_subset (seen G a))
  have he : value (weight K) (∅ : Finset (Label n a)) = Root.base n a K := by
    rw [value,as_sum]
    simp [weight,apart,fits,Root.base]
  rw [he,card_empty,Nat.cast_zero,sub_zero] at hp
  exact hp

theorem mean_at_root (hk : Bracket n a K) (hz : Root.base n a K = 0) :
    |Menu.average (n:=n) (F a K)| ≤ log (1+ceiling n a)*expected n a := by
  have hn : 0 ≤ Menu.average (n:=n) (F a K) := by
    apply div_nonneg _ (by positivity)
    exact sum_nonneg fun G _ => hz ▸ Root.graph_base G
  have hh := sum_le_sum (s := univ) (fun G _ => base_gap hk G)
  simp only [hz,sub_zero,← mul_sum,mean_count] at hh
  rw [abs_of_nonneg hn,Menu.average,div_le_iff₀ (by positivity)]
  exact hh.trans_eq (by ring)

theorem center_bound (hk : Bracket n a (center n a)) (hz : Root.base n a (center n a) = 0)
    (he : 0 ≤ price n a b) :
    |Menu.center n a b (price n a b) (offset n a b) (center n a)| ≤
      log (1+ceiling n a)*expected n a + (price n a b)^2*expected n b := by
  rw [Menu.center,add_assoc]
  exact (abs_add_le _ _).trans (add_le_add (mean_at_root hk hz)
    (offset_bound he (by unfold expected; positivity)))

#print axioms center_bound
end Response.Zigzag.Replica.MenuAnchor
