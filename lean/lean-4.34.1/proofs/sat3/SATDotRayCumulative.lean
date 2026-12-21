module

public import SATDotRayCutSum
@[expose] public section

/-! The normalized positive maps move only to the right. The following
summation-by-parts argument never takes a ratio of prices belonging to
different bands. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Markov
open Finset Filter Topology
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

theorem partial_invoice (x p : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range n, p j*x j) = p n * mass x n +
      ∑ j ∈ range n, (p j - p (j+1))*mass x (j+1) := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,ih,mass_step]
    ring

theorem pushed {x y p : ℕ → ℝ} (hx : Prob x) (hy : Prob y)
    (hp : ∀ i, 0 ≤ p i) (hd : Antitone p)
    {X Y : ℝ} (hX : HasSum (fun j => p j*x j) X)
    (hY : HasSum (fun j => p j*conv x y j) Y) : Y ≤ X := by
  have h (n : ℕ) : mass (conv x y) n ≤ mass x n :=
    (conv_le _ _ n (fun i _ => hx.nonneg i) (fun j _ => hy.nonneg j)).trans
      (mul_le_of_le_one_right (mass_nn hx n) (hy.sub n))
  apply le_of_tendsto_of_tendsto hY.tendsto_sum_nat hX.tendsto_sum_nat
  filter_upwards with n
  rw [partial_invoice (conv x y) p,partial_invoice x p]
  refine add_le_add (mul_le_mul_of_nonneg_left (h n) (hp _)) (sum_le_sum ?_)
  exact fun i _ => mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr (hd (Nat.le_succ i)))

theorem group_mono : Monotone group := by
  apply monotone_nat_of_le_succ
  intro n
  unfold group
  split_ifs <;> omega

theorem price_nn (g t : ℕ) : 0 ≤ cost (costAt g t) := by unfold cost; positivity

theorem price_anti {g h t l : ℕ} (h₁ : g ≤ h) (h₂ : h ≤ 7)
    (h₃ : t ≤ l) (h₄ : l ≤ 26) : cost (costAt h l) ≤ cost (costAt g t) := by
  have hr : (List.range 7).all fun a => (List.range 27).all fun b =>
      decide (costAt (a+1) b ≤ costAt a b) := by decide +kernel
  have hc : (List.range 8).all fun a => (List.range 26).all fun b =>
      decide (costAt a (b+1) ≤ costAt a b) := by decide +kernel
  have hs : costAt h l ≤ costAt g l := by
    induction h, h₁ using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih =>
      exact le_trans (of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp hr n (List.mem_range.mpr (by omega))) l (List.mem_range.mpr (by omega))))
        (ih (by omega))
  have ht : costAt g l ≤ costAt g t := by
    clear hs
    induction l, h₃ using Nat.le_induction with
    | base => exact le_rfl
    | succ n _ ih =>
      exact le_trans (of_decide_eq_true (List.all_eq_true.mp
        (List.all_eq_true.mp hc g (List.mem_range.mpr (by omega))) n (List.mem_range.mpr (by omega))))
        (ih (by omega))
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hs.trans ht)) (by positivity)

theorem group_le (j : ℕ) : group j ≤ 7 := by unfold group;split_ifs <;> omega

def rightCost (i : Arms.Idx) (t r : ℕ) := incl (costAt (group r)) (actB i t)

theorem right_nonneg (i : Arms.Idx) (t r : ℕ) : 0 ≤ rightCost i t r :=
  (sum_bill i t (group r) (group_le _)).nonneg (fun j => mul_nonneg (price_nn _ _) ((prob_B i t).nonneg j))

theorem right_monotone (i : Arms.Idx) (t : ℕ) : Antitone (rightCost i t) := by
  intro a b hab
  apply hasSum_le _ (sum_bill i t (group b) (group_le _)) (sum_bill i t (group a) (group_le _))
  exact fun j => mul_le_mul_of_nonneg_right (price_anti (group_mono hab) (group_le _) le_rfl
    (min_le_right _ _)) ((prob_B i t).nonneg j)

theorem right_decr (i : Arms.Idx) (r : ℕ) : Antitone (fun t => rightCost i t r) := by
  apply antitone_nat_of_succ_le
  intro t
  apply pushed (p:=fun l => cost (costAt (group r) (min l 26))) (prob_B i t)
    (prob_kernel (Arms.u_mem i) (Arms.v_mem i)) (fun _ => price_nn _ _)
    (fun _ _ h => price_anti le_rfl (group_le _) (min_le_min_right _ h) (min_le_right _ _))
    (sum_bill i t (group r) (group_le _))
  simpa only [rightCost,actB_next] using sum_bill i (t+1) (group r) (group_le _)

theorem high_decr (i : Arms.Idx) {s t r l : ℕ} (hs : s ≤ r) (ht : t ≤ l) :
    highFee (actA i (r+1)) (actB i l) ≤ highFee (actA i (s+1)) (actB i t) := by
  have h : Antitone (fun k => highFee (actA i (k+1)) (actB i l)) := by
    apply antitone_nat_of_succ_le
    intro k
    refine pushed (prob_A i k) (prob_kernel (Arms.u_mem i) (Arms.v_mem i))
      (right_nonneg i l) (right_monotone i l) ?_ ?_
    · simpa only [rightCost,mul_comm] using sum_high i k l
    · have hh : actA i (k+1+1) = conv (actA i (k+1)) (kernel (Arms.u i) (Arms.v i)) :=
        funext fun j => actA_next i (k+1) j
      simpa only [rightCost,hh,mul_comm] using sum_high i (k+1) l
  apply le_trans (h hs)
  apply hasSum_le _ (sum_high i s l) (sum_high i s t)
  exact fun j => mul_le_mul_of_nonneg_left (right_decr i j ht) ((prob_A i s).nonneg j)

#print axioms high_decr
end Response.SATSign.Middle.NorthFinite.Atom.Markov

