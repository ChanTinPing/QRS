module

public import Mathlib.Tactic
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

/-- ON and OFF use the same terminal bits; a winning restored gate kills its entire rim pair. -/
def restoreRimPair (c x y : ℝ) (kill : Bool) : ℝ :=
  if kill then c * c else (x - c) * (y - c)

def restoreRimTwoScore (c a b d e : ℝ) (left right : Bool) : ℝ :=
  restoreRimPair c a b left * restoreRimPair c d e right

/-- Both eligible gates share the chord. The mark order is relevant only when both are eligible. -/
def restoreWinsLeft (g h earlier : Bool) : Bool := g && (!h || earlier)
def restoreWinsRight (g h earlier : Bool) : Bool := h && (!g || !earlier)

def restoreRimTwoIncrement (c a b d e : ℝ) (g h earlier : Bool) : ℝ :=
  restoreRimTwoScore c a b d e (restoreWinsLeft g h earlier) (restoreWinsRight g h earlier) -
    restoreRimTwoScore c a b d e false false

def restoreRimLeftIncrement (c a b d e : ℝ) (g : Bool) : ℝ :=
  restoreRimTwoScore c a b d e g false - restoreRimTwoScore c a b d e false false

def restoreRimRightIncrement (c a b d e : ℝ) (h : Bool) : ℝ :=
  restoreRimTwoScore c a b d e false h - restoreRimTwoScore c a b d e false false

def restoreRimInteraction (c a b d e : ℝ) (g h earlier : Bool) : ℝ :=
  restoreRimTwoIncrement c a b d e g h earlier -
    restoreRimLeftIncrement c a b d e g - restoreRimRightIncrement c a b d e h

theorem restore_rim_left_increment (c a b d e : ℝ) (g : Bool) :
    restoreRimLeftIncrement c a b d e g =
      if g then (-a * b + c * (a + b)) * ((d - c) * (e - c)) else 0 := by
  cases g <;> simp [restoreRimLeftIncrement,restoreRimTwoScore,restoreRimPair]
  ring

theorem restore_rim_right_increment (c a b d e : ℝ) (h : Bool) :
    restoreRimRightIncrement c a b d e h =
      if h then ((a - c) * (b - c)) * (-d * e + c * (d + e)) else 0 := by
  cases h <;> simp [restoreRimRightIncrement,restoreRimTwoScore,restoreRimPair]
  ring

theorem restore_rim_interaction_exact (c a b d e : ℝ) (g h earlier : Bool) :
    restoreRimInteraction c a b d e g h earlier =
      if g && h then
        if earlier then -restoreRimRightIncrement c a b d e true
        else -restoreRimLeftIncrement c a b d e true
      else 0 := by
  cases g <;> cases h <;> cases earlier <;>
    simp [restoreRimInteraction,restoreRimTwoIncrement,restoreRimLeftIncrement,
      restoreRimRightIncrement,restoreRimTwoScore,restoreRimPair,restoreWinsLeft,restoreWinsRight]

theorem restore_rim_interaction_zero (a b d e : ℝ) (g h earlier : Bool) :
    restoreRimInteraction 0 a b d e g h earlier = if g && h then a*b*d*e else 0 := by
  rw [restore_rim_interaction_exact,restore_rim_left_increment,restore_rim_right_increment]
  cases g <;> cases h <;> cases earlier <;> simp <;> ring

theorem restore_centered_pair_abs_le (c d e : ℝ) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hd : d ∈ Set.Icc (0:ℝ) 1) (he : e ∈ Set.Icc (0:ℝ) 1) :
    |(d-c)*(e-c)| ≤ 1 := by
  have hD : |d-c| ≤ 1 := abs_le.mpr ⟨by linarith [hd.1,hc.2],by linarith [hd.2,hc.1]⟩
  have hE : |e-c| ≤ 1 := abs_le.mpr ⟨by linarith [he.1,hc.2],by linarith [he.2,hc.1]⟩
  rw [abs_mul]
  exact (mul_le_mul hD hE (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

theorem restore_centered_pair_error (c d e : ℝ) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (hd : d ∈ Set.Icc (0:ℝ) 1) (he : e ∈ Set.Icc (0:ℝ) 1) :
    |(d-c)*(e-c)-d*e| ≤ 2*c := by
  have hE : |e-c| ≤ 1 := abs_le.mpr ⟨by linarith [he.1,hc.2],by linarith [he.2,hc.1]⟩
  rw [show (d-c)*(e-c)-d*e = -(c*(e-c)+d*c) by ring,abs_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul c (e-c),abs_mul d c,abs_of_nonneg hc.1,abs_of_nonneg hd.1]
  linarith only [mul_le_mul_of_nonneg_left hE hc.1,mul_le_mul_of_nonneg_right hd.2 hc.1]

theorem restore_interaction_right_error (c a b d e : ℝ) (hc : c ∈ Set.Icc (0:ℝ) 1)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    (hd : d ∈ Set.Icc (0:ℝ) 1) (he : e ∈ Set.Icc (0:ℝ) 1) :
    |(-restoreRimRightIncrement c a b d e true) - a*b*d*e| ≤ 4*c := by
  rw [restore_rim_right_increment]
  simp only [ite_true]
  rw [show -((a-c)*(b-c)*(-d*e+c*(d+e)))-a*b*d*e =
    (((a-c)*(b-c)-a*b)*(d*e))-((a-c)*(b-c))*(c*(d+e)) by ring]
  refine (abs_sub _ _).trans ?_
  have hDE0 := mul_nonneg hd.1 he.1
  have hDE : d*e ≤ 1 := (mul_le_mul hd.2 he.2 he.1 (by norm_num)).trans_eq (by norm_num)
  have hP : 0 ≤ c*(d+e) := mul_nonneg hc.1 (add_nonneg hd.1 he.1)
  rw [abs_mul _ (d*e),abs_mul ((a-c)*(b-c)) (c*(d+e)),abs_of_nonneg hDE0,abs_of_nonneg hP]
  have hA := mul_le_mul (restore_centered_pair_error c a b hc ha hb) hDE hDE0
    (mul_nonneg (by norm_num) hc.1)
  have hB := mul_le_mul (restore_centered_pair_abs_le c a b hc ha hb)
    (mul_le_mul_of_nonneg_left (show d+e≤2 by linarith [hd.2,he.2]) hc.1) hP (by norm_num)
  linarith only [hA,hB]

theorem restore_rim_interaction_center_error (c a b d e : ℝ) (g h earlier : Bool)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hd : d ∈ Set.Icc (0:ℝ) 1)
    (he : e ∈ Set.Icc (0:ℝ) 1) :
    |restoreRimInteraction c a b d e g h earlier -
      restoreRimInteraction 0 a b d e g h earlier| ≤ (if g && h then 4*c else 0) := by
  rw [restore_rim_interaction_exact,restore_rim_interaction_zero]
  cases hBoth : g && h
  · simp only [Bool.false_eq_true,ite_false,sub_self,abs_zero,le_refl]
  · simp only [ite_true]
    cases earlier
    · simp only [Bool.false_eq_true,ite_false]
      rw [show -restoreRimLeftIncrement c a b d e true - a*b*d*e =
          -restoreRimRightIncrement c d e a b true - d*e*a*b by
        rw [restore_rim_left_increment,restore_rim_right_increment]
        simp only [ite_true]
        ring]
      exact restore_interaction_right_error c d e a b hc hd he ha hb
    · simp only [ite_true]
      exact restore_interaction_right_error c a b d e hc ha hb hd he

end
end JSP960.TrueFourCycle
