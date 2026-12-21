module

public import Response.Regular.Out
@[expose] public section

open Real
noncomputable section
namespace Response.Regular

variable {B : Type*} [Fintype B]

theorem rare_nonneg {t x y : ℝ} (ht : 0 ≤ t) (hb : t ≤ 1/2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (a b rare : Bool) :
    0 ≤ rareMass t x y a b rare := by
  unfold rareMass
  split
  · exact hy
  · exact (gauge_bounds ht hb hx hy a b).1

theorem rare_pos {t x y : ℝ} (ht : 0 ≤ t) (hb : t ≤ 1/2)
    (hx : 0 < x) (hy : 0 < y) (a b rare : Bool) :
    0 < rareMass t x y a b rare := by
  unfold rareMass
  split
  · exact hy
  · have g := gauge_bounds ht hb hx.le hy.le a b
    exact pos_of_mul_pos_left ((mul_pos hx hy).trans_le g.2.1)
      (gauge_bounds ht hb hx.le hy.le b a).1

def stepMass (H J : B → B → ℝ) (hard rare : B → Bool) (t : ℝ) (a b : B) :=
  if rare a then J a b * out H b else
    gauge t (H a b) (productTable J (out H) a b) (hard a) (hard b) / out H a

def wordTest (H J : B → B → ℝ) (hard rare : B → Bool) (t : ℝ) (μ : B → ℝ) (a b : B) :=
  stepMass H J hard rare t a b / (J a b * μ b)

def stepNorm (H J : B → B → ℝ) (hard rare : B → Bool) (t : ℝ) (a : B) :=
  let s := ∑ b, stepMass H J hard rare t a b
  if 0 < s then s else 1

theorem step_norm_pos (H J : B → B → ℝ) (hard rare : B → Bool) (t : ℝ) (a : B) :
    0 < stepNorm H J hard rare t a := by
  unfold stepNorm
  dsimp only
  split <;> first | assumption | norm_num

variable {H J : B → B → ℝ} {t : ℝ}

theorem product_nn (pos : ∀ a b, 0 ≤ H a b) (jp : ∀ a b, 0 ≤ J a b) (a b : B) :
    0 ≤ productTable J (out H) a b := mul_nonneg (jp _ _) (mul_nonneg (out_nn pos _) (out_nn pos _))

theorem step_nn (pos : ∀ a b, 0 ≤ H a b) (jp : ∀ a b, 0 ≤ J a b)
    (ht : 0 ≤ t) (hb : t ≤ 1/2) (hard rare : B → Bool) (a b : B) :
    0 ≤ stepMass H J hard rare t a b := by
  unfold stepMass
  split
  · exact mul_nonneg (jp a b) (out_nn pos b)
  · exact div_nonneg (gauge_bounds ht hb (pos _ _) (product_nn pos jp _ _) _ _).1 (out_nn pos _)

theorem step_scaled (pos : ∀ a b, 0 ≤ H a b)
    (hard rare : B → Bool) (t : ℝ) (a b : B) :
    out H a * stepMass H J hard rare t a b =
      rareMass t (H a b) (productTable J (out H) a b) (hard a) (hard b) (rare a) := by
  unfold stepMass rareMass
  split
  · unfold productTable; ring
  · rcases (out_nn pos a).eq_or_lt with e | h
    · have z := le_antisymm ((out_bound pos a b).trans e.ge) (pos a b)
      cases hard a <;> cases hard b <;> simp [productTable,← e,z,gauge]
    · exact mul_div_cancel₀ _ h.ne'

end Response.Regular
