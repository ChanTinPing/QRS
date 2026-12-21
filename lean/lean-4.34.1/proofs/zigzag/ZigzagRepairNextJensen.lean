module

public import ZigzagRepairNextProfile
@[expose] public section

/-! A direct Jensen argument on vertices. In particular it absorbs
the remaining mean gap without estimates of its higher moments. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {P T : Finset (Block n)} {x c : ℝ} {upper : Bool}

theorem score_tangent (hc : 0 < c) (i : ℕ) (hi : 0 < i) :
    c * ((i:ℝ) - 2 * score x i - i * log c) ≤ i * exp (-2 * score x i / i) := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-2 * score x i / i - log c))
    (show 0 ≤ c * i by positivity)
  rw [exp_sub,exp_log hc] at h
  convert h using 1 <;> field_simp
  ring

theorem score_jensen (hc : 0 < c) (pos : ∀ A ∈ T, 0 < A.card) :
    c * ((points T:ℝ) - 2 * bill x T - points T * log c) ≤ exponentialBill x T := by
  have h := sum_le_sum (s:=T) (fun A ha => score_tangent (x:=x) hc _ (pos A ha))
  rw [←mul_sum,sum_sub_distrib,sum_sub_distrib,←mul_sum,←sum_mul,←Nat.cast_sum] at h
  exact h

theorem Profile.bill_lower (pr : Profile P b upper) (h : T ⊆ P)
    (hy : 0 < points T) (hb : 0 < b) :
    -(bill (points P) T) ≤ (points T:ℝ) *
      (log 1.85 - log ((points T:ℝ)/points P)) / 2 := by
  let x : ℝ := points P
  let y : ℝ := points T
  have hx : 0 < x := Nat.cast_pos.mpr pr.pos
  have yp : 0 < y := Nat.cast_pos.mpr hy
  let c : ℝ := 1.85 / (y/x)
  have cp : 0 < c := by unfold c; positivity
  have ec : c*y = 1.85*x := by unfold c; field_simp
  have hc : log c = log 1.85 - log (y/x) := log_div (by norm_num) (by positivity)
  have l : exponentialBill x T ≤ exponentialBill x P :=
    sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)
  have h' : ∀ A ∈ T, 0 < A.card := by
    intro A ha
    have := pr.low _ (h ha)
    omega
  have u : c * (y - 2 * bill x T - y * log c) ≤ c*y :=
    (score_jensen cp h').trans (l.trans (pr.tail.trans_eq ec.symm))
  have q := (mul_le_mul_iff_right₀ cp).mp u
  rw [hc] at q
  change -(bill x T) ≤ y * (log 1.85 - log (y/x)) / 2
  linarith only [q]

#print axioms Profile.bill_lower
end Witness

end Response.Zigzag.Replica.FibreRepair
