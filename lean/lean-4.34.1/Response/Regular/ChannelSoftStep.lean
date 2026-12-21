module

public import Response.Regular.ChannelSoftDelta
@[expose] public section

open Finset Matrix Response.Regular.Slot.Read
noncomputable section
namespace Response.Regular.Channel
variable {C : Type} [Fintype C] [DecidableEq C] {n d : ℕ} {p : ℝ}

theorem soft_step (g : FixedInput C (n+1) p) (v : Labels C → ℝ)
    (hv : ∀ i j, i ≠ j → hard v i j = 0) (i : C) :
    soft (Slot.step C (n+1) p *ᵥ v) i =
      rare p (Fintype.card C) n * ((∑ j, soft v j) - soft v i) := by
  rw [soft,action g _ _ (by trivial),action g _ _ (by trivial),
    ← sub_div,← sum_sub_distrib]
  simp only [← sum_sub_distrib,soft_term p v hv i]
  rw [sum_comm]
  simp only [sum_ite_eq',mem_univ,↓reduceIte,← mul_sum]
  rw [sum_comm (s:=univ) (t:=univ.erase i),← sum_erase_eq_sub (mem_univ i)]
  have e (j) (hj : j ∈ univ.erase i) :
      (∑ x : Fin n → Option C, (if absent (hardSet C) x = {some j,some i} then
        wordMass (plantedLetter C p) x else 0)*soft v j) =
        twoMissing p (Fintype.card C) n * soft v j := by
    rw [← sum_mul,specified p n j i (mem_erase.mp hj).1]
  rw [sum_congr rfl e,← mul_sum,rare]
  have z := g.letter none
  field_simp

end Response.Regular.Channel
