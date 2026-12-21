module

public import SATDotRayCumulative
public import SATDotRayHighTariff
@[expose] public section

/-! Each omitted row is billed directly at its physical denominator. -/
noncomputable section
namespace Response.SATSign.Middle.NorthFinite.Atom.Markov.Schur
open Finset 
set_option maxHeartbeats 900000

abbrev Ix := ℕ × ℕ
def kept (a : Ix) : Prop := a.1 < 96 ∧ a.2 < 26
instance (a : Ix) : Decidable (kept a) := by unfold kept;infer_instance
def price (a : Ix) := bill (a.1+2) a.2

theorem pp (a : Ix) : 0 < price a := by
  have h : (List.range 8).all fun g => (List.range 27).all fun t =>
    decide (0 < costAt g t) := by decide +kernel
  have hn : 0 < costAt (group (a.1+2)) (min a.2 26) := by
    exact of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp h _ (List.mem_range.mpr (Nat.lt_succ_of_le (group_le _))))
      _ (List.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _))))
  unfold price bill cost
  positivity

def pos (a b : Ix) := branch Arms.w Arms.u Arms.v (fun i => 1-Arms.u i-Arms.v i)
  a.1 a.2 b.1 b.2

def out (a b : Ix) := if kept a ∧ kept b then (0:ℝ) else pos a b

theorem pos_pos (a b : Ix) : 0 ≤ pos a b := by
  rw [pos,product]
  exact sum_nonneg fun i _ => mul_nonneg
    (mul_nonneg (Arms.w_nonneg i) ((prob_A i (a.1+1)).nonneg _)) ((prob_B i _).nonneg _)

theorem recip (a b : Ix) : out a b / weight a.1 = out b a / weight b.1 := by
  simp only [out,and_comm]
  split
  · simp
  · exact branch_swap Arms.w Arms.u Arms.v (fun i => 1-Arms.u i-Arms.v i)
      (Equiv.prodComm _ _) Arms.w_flip Arms.u_flip Arms.v_flip
      (fun i => by change 1-Arms.u i.swap-Arms.v i.swap = _; rw [Arms.u_flip,Arms.v_flip];ring)
      a.1 a.2 b.1 b.2

def grid (k : ℕ) := range k ×ˢ range k

theorem invoice (i : Arms.Idx) (s t k : ℕ) (p : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (b : ℝ)
    (hp : ∀ r l, 0 ≤ p r l)
    (ht : ∀ r, HasSum (fun l => p r l * actB i t l) (f r))
    (hs : HasSum (fun r => actA i (s+2) r * f r) b) :
    (∑ j ∈ grid k, actA i (s+2) (j.1+2) * actB i t j.2 * p (j.1+2) j.2) ≤ b := by
  have ht' (r l : ℕ) := mul_nonneg (hp r l) ((prob_B i t).nonneg l)
  have hf (r : ℕ) : 0 ≤ f r := (ht r).nonneg (ht' r)
  have hh := sum_le_hasSum ((range k).image (fun r => r+2))
    (fun r _ => mul_nonneg ((prob_A i (s+1)).nonneg r) (hf r)) hs
  rw [sum_image (by intro a _ b _ he; exact Nat.add_right_cancel he)] at hh
  rw [grid,sum_product]
  refine le_trans (sum_le_sum ?_) hh
  intro r _
  have h := mul_le_mul_of_nonneg_left
    (sum_le_hasSum (range k) (fun l _ => ht' (r+2) l) (ht (r+2)))
    ((prob_A i (s+1)).nonneg (r+2))
  rw [mul_sum] at h
  apply le_trans _ h
  exact le_of_eq (sum_congr rfl (fun l _ => by ring))

def high (a : Ix) := ∑ i, Arms.w i * highFee (actA i (a.1+2)) (actB i a.2)
def low (a : Ix) := ∑ i, Arms.w i * ExactFee full last (actA i (a.1+2)) (actB i a.2)
def diagonal (a : Ix) := (if kept a then low a else high a) / price a

theorem row_bound (a : Ix) (k : ℕ) :
    (∑ b ∈ grid k, out a b * price b) ≤ diagonal a * price a := by
  have h (b : Ix) : out a b * price b =
      ∑ i, Arms.w i * (actA i (a.1+2) (b.1+2) * actB i a.2 b.2 *
        (if kept a then omitted (b.1+2) b.2 else bill (b.1+2) b.2)) := by
    by_cases ha : kept a
    · have he : omitted (b.1+2) b.2 = if kept b then 0 else price b := by
        by_cases hb : kept b
        · rw [ite_eq_left hb,omitted,ite_eq_left (show b.1+2 < 98 from by have := hb.1;omega),ite_eq_left hb.2]
        · rw [ite_eq_right hb,omitted]
          unfold kept at hb
          split
          · rw [ite_eq_right (by omega),full,ite_eq_right (by omega),price,bill,min_eq_right (by omega)]
          · rfl
      by_cases hb : kept b
      · simp [out,ha,hb,he]
      · simp only [out,ha,hb,he,ite_true,ite_false,true_and,pos,product,sum_mul]
        exact sum_congr rfl (fun _ _ => by ring)
    · simp only [out,ha,false_and,ite_false,pos,product,sum_mul,price]
      exact sum_congr rfl (fun _ _ => by ring)
  rw [diagonal,div_mul_cancel₀ _ (pp a).ne']
  simp only [h]
  rw [sum_comm]
  by_cases ha : kept a
  · simp only [ha,ite_true,low]
    apply sum_le_sum
    intro i _
    rw [←mul_sum]
    refine mul_le_mul_of_nonneg_left
      (invoice i _ _ _ omitted _ _ ?_ (sum_omitted i a.2) (sum_low i (a.1+1) a.2)) (Arms.w_nonneg i)
    intro r l
    unfold omitted bill cost
    split_ifs <;> positivity
  · simp only [ha,ite_false,high]
    apply sum_le_sum
    intro i _
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left
      (invoice i _ _ _ bill _ _ (fun _ _ => price_nn _ _)
       (fun r => sum_bill i a.2 (group r) (group_le _)) (sum_high i (a.1+1) a.2))
      (Arms.w_nonneg i)

#print axioms row_bound
end Response.SATSign.Middle.NorthFinite.Atom.Markov.Schur

