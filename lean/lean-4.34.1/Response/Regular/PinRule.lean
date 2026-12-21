module

public import Response.Regular.PinSlots
public import Response.Regular.TwoMissInversion
@[expose] public section

noncomputable section
namespace Response.Regular

structure PinRule (ι A Γ : Type*) [Fintype ι] where
  states : Finset Γ
  event : (ι → A) → ℝ
  mark : (ι → A) → ι → Bool
  coeff : Γ → ℝ
  permit : Γ → ι → A → ℝ
  flag : Γ → ι → A → Bool
  expand : ∀ (x : ι → A) (f : ι → Bool → ℝ),
    event x * (∏ i, f i (mark x i)) =
    ∑ γ ∈ states, coeff γ * ∏ i, permit γ i (x i) * pinDifference (f i) (flag γ i (x i))

variable {ι A : Type*} [Fintype ι] [Fintype A] [DecidableEq ι] [DecidableEq A]

def hardRule (R U : Finset A) : PinRule ι A (A → PinCode ι) where
  states := Finset.univ
  event x := if R ⊆ Finset.univ.image x then 1 else 0
  mark := singletonAt U
  coeff := pinSign R U
  permit := pinSlots
  flag w i b := pinFlag (w b) i
  expand := by
    intro x f
    rw [← all_colours_pins R U x f]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [pin_slots_factor,Finset.prod_mul_distrib,mul_assoc]

def softRule (S : Finset A) : PinRule ι A (Finset A) where
  states := S.powerset
  event x := if 2 ≤ (S \ Finset.univ.image x).card then 1 else 0
  mark _ _ := false
  coeff := twoMissSign
  permit T _ b := if b ∈ T then 0 else 1
  flag _ _ _ := false
  expand := by
    intro x f
    rw [← two_miss_on_word,Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_mul_distrib,mul_assoc]
    rfl

end Response.Regular
