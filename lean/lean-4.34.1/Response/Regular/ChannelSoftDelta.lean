module

public import Response.Regular.ChannelSeen
@[expose] public section

open Finset Matrix Response.Regular.Slot.Read
noncomputable section
namespace Response.Regular.Channel
variable {C : Type} [Fintype C] [DecidableEq C] {n d : ℕ} {p : ℝ}

theorem soft_delta (v : Labels C → ℝ) (i : C)
    (x : Fin n → Option C) (h : 2 ≤ (absent (hardSet C) x).card) :
    v (signal (oneTail (some i) x),none) - v (signal (oneTail none x),none) =
      ∑ j ∈ univ.erase i, if absent (hardSet C) x = {some j,some i} then soft v j else 0 := by
  rw [many (oneTail none x) (by rwa [absent_none])]
  have e (j) (hj : j ∈ univ.erase i) :
      absent (hardSet C) x = {some j,some i} ↔ signal (oneTail (some i) x) = some j := by
    rw [seen x i j h,and_iff_right (mem_erase.mp hj).1]
  rw [sum_congr rfl (fun j hj => if_congr (e j hj) rfl rfl)]
  cases t : signal (oneTail (some i) x) with
  | none => simp
  | some a =>
    have ne := ((seen x i a h).mp t).1
    simp [ne,soft]

theorem soft_term (p : ℝ) (v : Labels C → ℝ) (hv : ∀ i j, i ≠ j → hard v i j = 0)
    (i : C) (b : Option C) (x : Fin n → Option C) :
    rest p none (some i) v b x - rest p none none v b x =
      if b = none then plantedLetter C p none *
        (∑ j ∈ univ.erase i, (if absent (hardSet C) x = {some j,some i} then
          wordMass (plantedLetter C p) x else 0) * soft v j) else 0 := by
  cases b with
  | some b =>
    by_cases h : gives (oneTail (some b) x) none
    · simp [rest,h,unchanged v hv x i b h]
    simp [rest,h]
  | none =>
    by_cases h : gives (oneTail none x) none
    · rw [rest,rest,ite_eq_left h,ite_eq_left h,ite_eq_left rfl,← mul_sub,
        soft_delta v i x (enough _ _ h)]
      simp only [mul_assoc,mul_sum,ite_mul,mul_ite,mul_zero,zero_mul]
    have z (j) (hj : j ∈ univ.erase i) :
        absent (hardSet C) x ≠ {some j,some i} := by
      intro e
      apply h
      rw [gives,absent_none,e]
      simp [(mem_erase.mp hj).1]
    rw [sum_eq_zero (s:=univ.erase i)
      (f:=fun j => (if absent (hardSet C) x = {some j,some i} then
        wordMass (plantedLetter C p) x else 0) * soft v j) (fun j hj => by simp [z j hj])]
    simp [rest,h]

end Response.Regular.Channel
