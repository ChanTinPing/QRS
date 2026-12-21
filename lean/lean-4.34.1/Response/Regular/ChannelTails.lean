module

public import Response.Regular.SlotReplica
public import Response.Regular.SlotRead
@[expose] public section

open Finset Matrix Response.Regular.Slot.Read
noncomputable section
namespace Response.Regular.Channel
variable {C : Type} [Fintype C] [DecidableEq C] {n d : ℕ} {p : ℝ}

def oneTail (y : Option C) (x : Fin d → Option C) : Fin (d+1) → Option C := Fin.cons y x

omit [Fintype C] [DecidableEq C] in
theorem tail_zero (y : Option C) (x : Fin d → Option C) :
    without (oneTail y x) 0 = x := by
  ext i
  simp [without,oneTail]

omit [Fintype C] [DecidableEq C] in
theorem tail_one (y b : Option C) (x : Fin d → Option C) :
    without (oneTail y (oneTail b x)) (Fin.succ 0) = oneTail y x := by
  ext i
  cases i using Fin.cases <;> simp [without,oneTail]

theorem test (v : Labels C → ℝ) (i j : Fin (n+1)) (h : i ≠ j) (a : Labels C) :
    (Slot.step C n p *ᵥ v) a =
      (∑ x : Fin (n+1) → Option C,
        starLaw p x * (if portPair x i = a.swap then v (portPair x j) else 0)) /
      headTable p n a.1 a.2 := by
  rw [← good_sum]
  unfold Matrix.mulVec dotProduct
  simp only [Slot.entry p _ _ i j h,Slot.two,div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases e : portPair x.val i = a.swap
  · rw [sum_eq_single (portPair x.val j)]
    · simp [Slot.hit,Slot.singlePort,e]
    · intro w _ ne
      have neg : Slot.hit Slot.singlePort w j x = 0 := ite_eq_right (Ne.symm ne)
      rw [neg,mul_zero,zero_mul]
    · simp
  simp [Slot.hit,Slot.singlePort,e]

theorem collapse (x : Fin n → Option C) (a b y : Option C)
    (ok : allowed a b) :
    (if portPair (oneTail y x) 0 = (a,b) then starLaw p (oneTail y x) else 0) =
      if y = b then (if gives x a then
        plantedLetter C p b * wordMass (plantedLetter C p) x / Z p (Fintype.card C) (n+1)
        else 0) else 0 := by
  by_cases e : y = b
  · subst y
    have eq : portPair (oneTail b x) 0 = (signal x,b) := by rw [portPair,tail_zero]; simp [oneTail]
    rw [eq]
    by_cases q : 1 ≤ (Response.Regular.absent (hardSet C) (oneTail b x)).card
    · have h := valid_without _ 0 q
      rw [tail_zero] at h
      simp [signal_spec x h,starLaw,q,show wordMass (plantedLetter C p) (oneTail b x) = _
        from word_head _ b x]
    have z : ¬ gives x a := fun g => q ((valid_head x a b g).mpr ok)
    simp [z,starLaw,q]
  · have eq : portPair (oneTail y x) 0 ≠ (a,b) := by simp [portPair,oneTail,e]
    simp [eq,e]

end Response.Regular.Channel
