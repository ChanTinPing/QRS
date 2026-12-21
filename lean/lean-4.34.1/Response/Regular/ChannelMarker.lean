module

public import Response.Regular.ChannelHardInput
public import Response.Regular.ChannelSoftInput
@[expose] public section

open Finset Matrix Response.Regular.Slot.Read
noncomputable section
namespace Response.Regular.Channel
variable {C : Type} [Fintype C] [DecidableEq C] {n d : ℕ} {p : ℝ}

def marker (i : C) (a : Labels C) := if a.2 = some i then (1:ℝ) else 0

theorem marked (g : FixedInput C (n+1) p) (a b : Option C)
    (ok : allowed a b) (i : C) :
    (Slot.step C (n+1) p *ᵥ marker i) (b,a) =
      p * (∑ x : Fin n → Option C, if gives (oneTail (some i) x) a then
        wordMass (plantedLetter C p) x else 0) /
        (Z p (Fintype.card C) (n+1) * plantedLetter C p a) := by
  rw [action g a b ok,sum_eq_single (some i),mul_sum]
  · congr 1
    refine sum_congr rfl fun x _ => ?_
    simp [rest,marker,plantedLetter,mul_ite]
  · intro j _ ne
    simp [rest,marker,ne]
  simp

theorem marker_soft (g : FixedInput C (n+1) p) (b : Option C) (i : C) :
    (Slot.step C (n+1) p *ᵥ marker i) (b,none) = gamma p (Fintype.card C) n := by
  rw [marked g none b trivial,soft_input,gamma_identity g]

theorem marker_hard (g : FixedInput C (n+1) p) (b : Option C) (i j : C)
    (ok : b ≠ some j) :
    (Slot.step C (n+1) p *ᵥ marker i) (b,some j) =
      if i = j then 0 else beta p (Fintype.card C) n := by
  rw [marked g (some j) b ok,input_hard]
  split
  · simp
  rw [plantedLetter,mul_comm _ p,mul_div_mul_left _ _ (Low.limits g).1.ne',beta_identity g]

end Response.Regular.Channel
