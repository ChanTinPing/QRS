module

public import Response.Regular.ChannelTails
public import Response.Regular.SlotDouble
@[expose] public section

open Finset Matrix Response.Regular.Slot.Read
noncomputable section
namespace Response.Regular.Channel
variable {C : Type} [Fintype C] [DecidableEq C] {n d : ℕ} {p : ℝ}

variable (g : FixedInput C (n+1) p)

include g

theorem support (a : Labels C) : headTable p (n+1) a.1 a.2 ≠ 0 ↔ allowed a.1 a.2 := by
  rw [head_formula g.equation g.norm]
  split
  next h => exact iff_of_true (div_pos (mul_pos (g.letter _) (g.letter _)) g.qpos).ne' h
  next h => simp [h]

theorem row (a : Labels C) (ok : allowed a.1 a.2) :
    (∑ b, Slot.step C (n+1) p a b) = 1 :=
  (Slot.stochastic (Pivot.single_base g) (head_reversal g.equation g.norm)
    (by omega) a).trans (ite_eq_right ((support g a).mpr ok))

theorem absent_column (a b : Labels C) (bad : ¬ allowed b.1 b.2) :
    Slot.step C (n+1) p a b = 0 := by
  have e := not_ne_iff.mp (mt (support g b).mp bad)
  rw [Slot.step,Slot.transition,of_apply,Slot.symmetric _ _ a.swap]
  have z := Slot.absent (Pivot.single_base g) e a.swap
  rw [show Slot.pairs (Slot.singlePort (n:=n+1)) (fun x => starLaw p x.val) b a.swap = 0 from z,
    zero_div]

theorem dead (v : Labels C → ℝ) (i : C) :
    (Slot.reduced C (n+1) p *ᵥ v) (some i,some i) = 0 := by
  have e : headTable p (n+1) (some i) (some i) = 0 := by
    rw [head_formula g.equation g.norm]
    simp [allowed]
  unfold Matrix.mulVec dotProduct
  simp [Slot.reduced,Slot.step,Slot.transition,Slot.limitRow,Slot.projector,e]

theorem subtract (v : Labels C → ℝ) (a : Labels C) (ok : allowed a.1 a.2) :
    (Slot.reduced C (n+1) p *ᵥ v) a =
      (Slot.step C (n+1) p *ᵥ v) a -
        ∑ b : Labels C, headTable p (n+1) b.1 b.2 * v b := by
  rw [Slot.reduced,Matrix.sub_mulVec,Pi.sub_apply]
  simp [Slot.limitRow,Slot.projector,Matrix.mulVec,dotProduct,(support g a).mpr ok]

end Response.Regular.Channel
