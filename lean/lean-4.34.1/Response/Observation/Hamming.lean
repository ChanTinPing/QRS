module

public import Response.Observation.Code
@[expose] public section
open Finset Response.ER Real
noncomputable section
namespace Response.Observation
open ER.Probe (avg)
variable {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y]

def charge (c : ℝ) (a b : Bool) := if a = b then (0:ℝ) else c
def distance (e : Y → I → Bool) (c : ℝ) (y z : Y) :=
  ∑ i, charge c (e y i) (e z i)

omit [DecidableEq I] [Fintype Y] in
theorem dist_triangle (e : Y → I → Bool) {c : ℝ} (hc : 0 ≤ c) (x y z : Y) :
    distance e c y z ≤ distance e c x z + distance e c y x := by
  unfold distance
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold charge
  split_ifs <;> first | linarith | grind

theorem volume (e : Y → I → Bool) (he : Function.Injective e) (c : ℝ) (z : Y) :
    ∑ y, exp (-distance e c y z) ≤ (1 + exp (-c)) ^ Fintype.card I := by
  classical
  let f (i : I) (b : Bool) := exp (-charge c b (e z i))
  have hh (i : I) : ∑ b, f i b = 1+exp (-c) := by
    unfold f charge
    cases e z i <;> simp [add_comm]
  have ha (y : Y) : exp (-distance e c y z) = ∏ i, f i (e y i) := by
    unfold distance f
    rw [← sum_neg_distrib,exp_sum]
  simp only [ha]
  have hb := sum_le_sum_of_subset_of_nonneg
    (f := fun v : I → Bool => ∏ i, f i (v i)) (subset_univ (univ.image e))
    (fun v _ _ => prod_nonneg fun i _ => (exp_pos _).le)
  rw [sum_image he.injOn,← Fintype.prod_sum f] at hb
  simpa only [hh,prod_const,card_univ] using hb

theorem compare_entropy (e : Y → I → Bool) (he : Function.Injective e)
    {c : ℝ} (hc : 0 ≤ c) (p q : Probe.Law Y) :
    ∃ F : Y → ℝ, (∀ x y, F y ≤ F x + distance e c y x) ∧
      Profile.entropy q - Profile.entropy p ≤
        avg q F - avg p F + Fintype.card I * exp (-c) := by
  refine ⟨length p (distance e c),fun x y => length_le _ _ (dist_triangle e hc) _ _,?_⟩
  have hp := on_target p (distance e c) (by intro x; simp [distance,charge])
  have hq := on_other p (distance e c) q (by positivity) (volume e he c)
  rw [log_pow] at hq
  have ht := log_le_sub_one_of_pos (show 0 < 1+exp (-c) by positivity)
  have hh := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) (Fintype.card I))
  linarith
end Response.Observation
#print axioms Response.Observation.compare_entropy
