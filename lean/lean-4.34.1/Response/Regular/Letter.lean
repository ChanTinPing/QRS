module

public import Response.Regular.Words
public import Mathlib.Data.Fintype.Option
@[expose] public section

noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C]

def hardSet (C : Type*) [Fintype C] [DecidableEq C] : Finset (Option C) :=
  Finset.univ.image some

theorem hard_card : (hardSet C).card = Fintype.card C := by
  rw [hardSet,Finset.card_image_of_injective _ (Option.some_injective C),Finset.card_univ]

def plantedLetter (C : Type*) [Fintype C] (p : ℝ) : Option C → ℝ
  | none => 1-Fintype.card C*p
  | some _ => p

omit [DecidableEq C] in
theorem letter_unit (p : ℝ) : ∑ a, plantedLetter C p a = 1 := by
  rw [Fintype.sum_option]
  simp only [plantedLetter,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

theorem hard_equal (p : ℝ) (a : Option C) (h : a ∈ hardSet C) :
    plantedLetter C p a = p := by
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp h
  rfl

def gives {d : ℕ} (x : Fin d → Option C) : Option C → Prop
  | none => 2 ≤ (absent (hardSet C) x).card
  | some c => absent (hardSet C) x = {some c}

instance givesDec {d : ℕ} (x : Fin d → Option C) (a : Option C) : Decidable (gives x a) := by
  cases a <;> unfold gives <;> infer_instance

theorem fixed_hard {k d : ℕ} {p : ℝ} (hk : 0 < k)
    (fp : (1-k*p)*Z p k d = Y p k d) :
    Z p k d - Z p (k-1) d = Z p k d * p := by
  have a : 0 < (k:ℝ) := by exact_mod_cast hk
  unfold Y Z at fp
  unfold Z
  apply mul_left_cancel₀ a.ne'
  linarith only [fp]

theorem output_mass {d : ℕ} {p : ℝ}
    (fp : (1-Fintype.card C*p)*Z p (Fintype.card C) d = Y p (Fintype.card C) d)
    (a : Option C) :
    (∑ x : Fin d → Option C, if gives x a then wordMass (plantedLetter C p) x else 0) =
      Z p (Fintype.card C) d * plantedLetter C p a := by
  cases a with
  | none =>
    have h := iid_Y (plantedLetter C p) (letter_unit p) (hardSet C) (hard_equal p) d
    rw [hard_card,← fp,mul_comm] at h
    exact h
  | some c =>
    have h := only_missing (plantedLetter C p) (letter_unit p) (hardSet C) (hard_equal p)
      d (a:=some c) (by simp [hardSet])
    rw [hard_card,fixed_hard (Fintype.card_pos_iff.mpr ⟨c⟩) fp] at h
    exact h

def allowed : Option C → Option C → Prop
  | none, _ => True
  | some i, b => b ≠ some i

instance allowedDec (a b : Option C) : Decidable (allowed a b) := by
  cases a <;> unfold allowed <;> infer_instance

theorem valid_head {d : ℕ} (x : Fin d → Option C) (a b : Option C)
    (ha : gives x a) :
    1 ≤ (absent (hardSet C) (Fin.cons b x : Fin (d+1) → Option C)).card ↔ allowed a b := by
  rw [absent_head]
  have e : absent ((hardSet C).erase b) x = (absent (hardSet C) x).erase b := by
    ext c
    simp only [absent,Finset.mem_sdiff,Finset.mem_erase]
    tauto
  rw [e]
  cases a with
  | none =>
    unfold gives at ha
    simp only [allowed,iff_true]
    by_cases h : b ∈ absent (hardSet C) x
    · rw [Finset.card_erase_of_mem h]; omega
    · rw [Finset.erase_eq_of_notMem h]; omega
  | some c =>
    unfold gives at ha
    rw [ha]
    by_cases h : b = some c
    · simp [h,allowed]
    · simp [allowed,h]

end Response.Regular
