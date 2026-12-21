module

public import ZigzagRepairNextScale
public import ZigzagRepairNextNearby
@[expose] public section

/-! Sum the exchange signals and convert their first moment into a
fraction of ambient graphs. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Distance

variable {z t : ℝ} {j : ℕ}

theorem Scale.one (h : Scale n b z t) (hj : 0 < j) :
    (∑ G : Graph n, signals G b j) ≤ Fintype.card (Graph n) * z^j := by
  have zp := h.pos
  have jp : (1:ℝ) ≤ j := by exact_mod_cast hj
  have bound (m : ℕ) (small : ∀ P ∈ lists n b j, ((2:ℝ)^m)^2 * (cover P).card ≤ n)
      (room : 2*((2:ℝ)^m)^2*(↑(b+1):ℝ) ≤ n)
      (u : squareScale n b m ≤ z^2*(j:ℝ)^4) :
      (∑ G : Graph n, signals G b j) ≤ Fintype.card (Graph n) * z^j := by
    have l : scale n b (2^m) / j^2 ≤ z := by
      rw [div_le_iff₀ (by positivity)]
      apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
      rw [mul_pow,←pow_mul]
      exact (scale_bound n b m).trans u
    have nn : 0 ≤ scale n b (2^m) := by
      have := weight_nn n b
      unfold scale rent
      positivity
    exact (signals_bound hj (one_le_pow₀ (by norm_num)) small room).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l _) (by positivity))
  rcases le_total (j:ℝ) t with a|a
  · refine bound 4 ?_ (by norm_num; simpa only [Nat.cast_add,Nat.cast_one] using h.room)
      (h.low.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ jp)))
    intro P p
    obtain ⟨s,m⟩ := mem_filter.mp p
    have r := m.bounds.2
    rw [(mem_powersetCard.mp s).2] at r
    have q := Nat.cast_le (α:=ℝ) |>.mpr r
    rw [Nat.cast_mul] at q
    norm_num only [show ((2:ℝ)^4)^2 = 256 by norm_num]
    linarith only [q,h.tiny,mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) (b+1))]
  refine bound 2 ?_ ?_ (h.high.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ h.cut.le a _) (by positivity)))
  · intro P p
    have m := (mem_filter.mp p).2
    have q : 16 * (cover P).card ≤ n := (Nat.mul_le_mul_left 16 m.bounds.2).trans (by rw [←mul_assoc]; exact m.room)
    norm_num
    exact_mod_cast q
  have u := h.room
  norm_num at u ⊢
  linarith only [u,Nat.cast_nonneg (α:=ℝ) b]

def alarm (n b : ℕ) := (univ : Finset (Graph n)).filter fun G =>
  1 ≤ ∑ k ∈ range n, signals G b (k+1)

theorem miss_nn (E : ER.Edges n) (G : Graph n) : 0 ≤ Zigzag.miss E G := by
  unfold Zigzag.miss; split <;> norm_num

theorem signals_nn (G : Graph n) (b j : ℕ) : 0 ≤ signals G b j :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => miss_nn _ _

theorem Scale.alarm_le (h : Scale n b z t) : fraction (alarm n b) ≤ 2*z := by
  let F (G : Graph n) := ∑ k ∈ range n, signals G b (k+1)
  have a : ((alarm n b).card:ℝ) ≤ ∑ G : Graph n, F G := by
    calc
      _ = ∑ _ ∈ alarm n b, (1:ℝ) := by simp
      _ ≤ ∑ G ∈ alarm n b, F G := sum_le_sum (fun _ e => (mem_filter.mp e).2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
        sum_nonneg (fun _ _ => signals_nn _ _ _))
  unfold F at a
  rw [sum_comm] at a
  have hp := h.pos
  unfold fraction
  apply (div_le_iff₀ (by positivity)).mpr
  refine a.trans ((sum_le_sum (fun j _ => h.one (Nat.succ_pos j))).trans ?_)
  simp only [←mul_sum,pow_succ,←sum_mul]
  have u : (∑ j ∈ range n, z^j) ≤ 2 :=
    (sum_le_sum fun j _ => pow_le_pow_left₀ hp.le h.small j).trans (half_sum _)
  rw [mul_comm (2*z)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u hp.le) (by positivity)

#print axioms Scale.alarm_le
end Distance

end Response.Zigzag.Replica.FibreRepair
