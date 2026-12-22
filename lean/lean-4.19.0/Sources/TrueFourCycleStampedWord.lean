module

public import TrueFourCycleMixedClosedMass
public import TrueFourCyclePivotStamp
@[expose] public section

/-! A fixed stamp consists of the actual numeric scaffold, two small
edge-dictionary indices for its real pivot, and one job letter per
retained physical birth. No information about unretained offer jobs
or chronological permutations is stored. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

abbrev StampedMixedShape (n r b j c J : ℕ) :=
  NumericShapeCode n r b j c × (Fin (r+2*b+j) × Fin (r+2*b+j)) × (Fin b → Fin J)

def decodeMixedJobWord {b J : ℕ} (G : LabelledPlane PhysicalShapeNode)
    (hG : G.shapeBan.card = b) (fallback : Fin J) (word : Fin b → Fin J)
    (T : Offer) : Fin J :=
  if h : T ∈ G.shapeBan then
    word (Fin.cast hG (G.shapeBan.equivFin ⟨T,h⟩))
  else fallback

theorem mixedJobWord_represents_on_ban {b J : ℕ} (G : LabelledPlane PhysicalShapeNode)
    (hG : G.shapeBan.card = b) (fallback : Fin J) (job : Offer → Fin J) :
    ∃ word, ∀ T ∈ G.shapeBan, decodeMixedJobWord G hG fallback word T = job T := by
  classical
  let word (i : Fin b) := job (G.shapeBan.equivFin.symm (Fin.cast hG.symm i)).val
  refine ⟨word,fun T hT => ?_⟩
  simp [decodeMixedJobWord,hT,word]

theorem allPhysicalBirths_have_job_word {m J : ℕ}
    (ty : Fin m → Offer) (hTy : Function.Injective ty)
    (fallback : Fin J) (tag : Fin m → Fin J) :
    ∃ job : Offer → Fin J, ∀ i, job (ty i) = tag i := by
  classical
  let job (T : Offer) := if h : ∃ i, ty i = T then tag (Classical.choose h) else fallback
  refine ⟨job,fun i => ?_⟩
  have h : ∃ j, ty j = ty i := ⟨i,rfl⟩
  unfold job
  rw [dite_eq_left h, hTy (Classical.choose_spec h)]

theorem stamped_mixed_shape_card (n r b j c J : ℕ) :
    Fintype.card (StampedMixedShape n r b j c J) ≤
      (27^3*n*J)^b*((27^c)^j * 2^((2*c+2)*j+2))*(r+b+j+1)^((2*c+2)*j+2) := by
  calc
    _ = Fintype.card (NumericShapeCode n r b j c)*((r+2*b+j)*(r+2*b+j)*J^b) := by
      change Fintype.card
        (NumericShapeCode n r b j c × ((Fin (r+2*b+j) × Fin (r+2*b+j)) × (Fin b → Fin J))) = _
      rw [Fintype.card_prod]
      congr 1
      simp
    _ ≤ ((27^3*n)^b * (27^c*(2*(r+b+j+1))^(2*c+2))^j)*
        ((r+2*b+j)*(r+2*b+j)*J^b) :=
      Nat.mul_le_mul_right _ (numeric_entropy_polynomial_le n r b j c)
    _ ≤ ((27^3*n)^b * (27^c*(2*(r+b+j+1))^(2*c+2))^j)*
        ((2*(r+b+j+1))*(2*(r+b+j+1))*J^b) := by
      have hp : r+2*b+j ≤ 2*(r+b+j+1) := by omega
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul hp hp))
    _ = _ := by
      simp only [mul_pow,← pow_mul]
      rw [pow_add 2 ((2*c+2)*j) 2,pow_add (r+b+j+1) ((2*c+2)*j) 2]
      ring

end
end JSP960.TrueFourCycle

