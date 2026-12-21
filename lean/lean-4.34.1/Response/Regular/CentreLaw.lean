module

public import Response.Regular.Coupling
@[expose] public section

noncomputable section
namespace Response.Regular

def centreHard (k n : ℕ) (p : ℝ) := (1-Y p k n/Z p k n)/k

variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}

theorem signal_weight {p : ℝ} (hz : 0 < Z p (Fintype.card C) d) (a : Option C) :
    (∑ x : GoodWord C d, starLaw p x.val*(if signal x.val = a then 1 else 0)) =
      plantedLetter C (centreHard (Fintype.card C) d p) a := by
  let k := Fintype.card C
  have m (x : Fin d → Option C) :
      starLaw p x * (if signal x = a then 1 else 0) =
      (if gives x a then wordMass (plantedLetter C p) x else 0)/Z p k d := by
    by_cases u : 1 ≤ (absent (hardSet C) x).card
    · rw [starLaw,ite_eq_left u]
      by_cases v : signal x = a
      · simp only [v,(signal_spec x u a).mp v,↓reduceIte,mul_one,k]
      · simp [v,mt (signal_spec x u a).mpr v]
    · have b : ¬gives x a := by
        cases a with
        | none => unfold gives; omega
        | some c => intro e; unfold gives at e; simp [e] at u
      rw [starLaw,ite_eq_right u,ite_eq_right b,zero_div,zero_mul]
  rw [good_sum p (fun x => if signal x = a then 1 else 0)]
  simp only [m,div_eq_mul_inv,← Finset.sum_mul]
  cases a with
  | none =>
    have h := iid_Y (plantedLetter C p) (letter_unit p) (hardSet C) (hard_equal p) d
    rw [hard_card] at h
    unfold tailMass at h
    simp only [gives,h,plantedLetter,centreHard,k]
    by_cases g : Fintype.card C = 0
    · have z : Z p (Fintype.card C) d = 0 := by simp [g,Z,hit]
      linarith
    · have a : (Fintype.card C:ℝ) ≠ 0 := by exact_mod_cast g
      rw [mul_div_cancel₀ _ a]
      ring
  | some c =>
    have h := only_missing (plantedLetter C p) (letter_unit p) (hardSet C) (hard_equal p)
      d (a:=some c) (by simp [hardSet])
    rw [hard_card] at h
    simp only [gives,h,plantedLetter,centreHard,k]
    have g : 0 < (Fintype.card C:ℝ) := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨c⟩
    field_simp
    unfold Y Z
    ring

theorem paired_centres {p : ℝ} (hz : 0 < Z p (Fintype.card C) (d+1)) (a : Labels C) :
    fiber (centres (C:=C) (d:=d)) (pairedLaw p) a =
      plantedLetter C (centreHard (Fintype.card C) (d+1) p) a.1 *
      plantedLetter C (centreHard (Fintype.card C) (d+1) p) a.2 := by
  rw [← signal_weight hz a.1,← signal_weight hz a.2]
  let g := fun (b : Option C) (x : GoodWord C (d+1)) => if signal x.val = b then (1:ℝ) else 0
  rw [← independent_moment p (g a.1) (g a.2)]
  unfold fiber
  refine Finset.sum_congr rfl fun x _ => ?_
  cases a with
  | mk i j =>
    simp only [centres,Prod.mk.injEq,g]
    split_ifs <;> first | ring1 | tauto

end Response.Regular
