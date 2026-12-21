module

public import Response.Regular.ChannelHardDelta
public import Response.Regular.TwoMissing
@[expose] public section

open Finset Matrix Response.Regular.Slot.Read
noncomputable section
namespace Response.Regular.Channel
variable {C : Type} [Fintype C] [DecidableEq C] {n d : ℕ} {p : ℝ}

def rare (p : ℝ) (k n : ℕ) := twoMissing p k n / Z p k (n+1)

theorem hard_term (p : ℝ) (v : Labels C → ℝ) (i j : C) (ne : i ≠ j) (b : Option C)
    (x : Fin n → Option C) :
    rest p (some j) (some i) v b x - rest p (some j) none v b x =
      if b = some i then p *
        (if absent (hardSet C) x = {some j,some i} then wordMass (plantedLetter C p) x else 0) *
          hard v j i else 0 := by
  by_cases h : gives (oneTail b x) (some j)
  · rw [rest,rest,ite_eq_left h,ite_eq_left h,← mul_sub,delta v i j ne b x h]
    by_cases e : b = some i
    · subst b
      simp [plantedLetter,mul_ite,ite_mul]
    simp [e]
  by_cases e : b = some i
  · subst b
    have r : absent (hardSet C) x ≠ {some j,some i} :=
      fun z => h ((gives_pair _ _ _).mpr ⟨by simp [Ne.symm ne],.inr z⟩)
    simp [rest,h,r]
  simp [rest,h,e]

theorem specified (p : ℝ) (n : ℕ) (i j : C) (ne : i ≠ j) :
    (∑ x : Fin n → Option C, if absent (hardSet C) x = {some i,some j} then
      wordMass (plantedLetter C p) x else 0) = twoMissing p (Fintype.card C) n := by
  simpa only [hard_card] using exactly_two_missing (plantedLetter C p) (letter_unit p)
    (hardSet C) (hard_equal p) n (a:=some i) (b:=some j)
    (by simp [hardSet]) (by simp [hardSet]) (by simpa)

theorem hard_step (g : FixedInput C (n+1) p) (v : Labels C → ℝ)
    (i j : C) (ne : i ≠ j) :
    hard (Slot.step C (n+1) p *ᵥ v) i j = rare p (Fintype.card C) n * hard v j i := by
  rw [hard,action g _ _ (by simp [allowed,ne]),action g _ _ (by simp [allowed]),
    ← sub_div,← sum_sub_distrib]
  simp only [← sum_sub_distrib,hard_term p v i j ne]
  rw [sum_comm]
  simp only [sum_ite_eq',mem_univ,↓reduceIte,← sum_mul,← mul_sum,specified p n j i (Ne.symm ne)]
  rw [plantedLetter,rare]
  have z : 0 < p := g.letter (some i)
  field_simp

end Response.Regular.Channel
