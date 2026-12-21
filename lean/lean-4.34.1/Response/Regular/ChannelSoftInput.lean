module

public import Response.Regular.ChannelSeen
public import Response.Regular.ChannelRates
@[expose] public section

open Finset Matrix Response.Regular.Slot.Read
noncomputable section
namespace Response.Regular.Channel
variable {C : Type} [Fintype C] [DecidableEq C] {n d : ℕ} {p : ℝ}

theorem exclude (x : Fin n → Option C) (i : C) (w : ℝ) :
    (if gives (oneTail (some i) x) none then w else 0) =
      (if 2 ≤ (absent (hardSet C) x).card then w else 0) -
        ∑ j ∈ univ.erase i, if absent (hardSet C) x = {some j,some i} then w else 0 := by
  by_cases h : 2 ≤ (absent (hardSet C) x).card
  · have e (j) (hj : j ∈ univ.erase i) :
        absent (hardSet C) x = {some j,some i} ↔ signal (oneTail (some i) x) = some j := by
      rw [seen x i j h,and_iff_right (mem_erase.mp hj).1]
    have t : 1 ≤ (absent (hardSet C) (oneTail (some i) x)).card := by
      rw [erased]
      by_cases q : some i ∈ absent (hardSet C) x
      · rw [card_erase_of_mem q]; omega
      rw [erase_eq_of_notMem q]; omega
    simp only [← signal_spec _ t]
    rw [sum_congr rfl (fun j hj => if_congr (e j hj) rfl rfl)]
    cases a : signal (oneTail (some i) x) with
    | none => simp [h]
    | some j => simp [h,((seen x i j h).mp a).1]
  have z (j) (hj : j ∈ univ.erase i) : absent (hardSet C) x ≠ {some j,some i} := by
    intro e
    apply h
    rw [e]
    simp [(mem_erase.mp hj).1]
  rw [ite_eq_right (fun t => h (enough _ _ t)),ite_eq_right h,
    sum_eq_zero (fun j hj => ite_eq_right (z j hj)),sub_zero]

theorem soft_input (p : ℝ) (i : C) (n : ℕ) :
    (∑ x : Fin n → Option C, if gives (oneTail (some i) x) none then
      wordMass (plantedLetter C p) x else 0) =
      Y p (Fintype.card C) n - ((Fintype.card C:ℝ)-1)*twoMissing p (Fintype.card C) n := by
  simp only [exclude,sum_sub_distrib]
  have t := iid_Y (plantedLetter C p) (letter_unit p) (hardSet C) (hard_equal p) n
  rw [hard_card] at t
  unfold tailMass at t
  rw [t,sum_comm]
  congr 1
  rw [sum_congr rfl (fun j hj => specified p n j i (mem_erase.mp hj).1),sum_const,
    card_erase_of_mem (mem_univ i),card_univ,nsmul_eq_mul,Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i⟩),
    Nat.cast_one]

end Response.Regular.Channel
