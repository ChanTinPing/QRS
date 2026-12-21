module

public import Mathlib.Basic.NNReal.Basic
public import Response.QRS.Coarse
public import Mathlib.Tactic.Ring
@[expose] public section
open NNReal Finset
noncomputable section
namespace Response.QRS

variable {B X : Type} [Fintype B] [Fintype X]

def precision (q : B → ℝ≥0) : ℝ := ∑ b, (normalizeMass q b:ℝ)^2
def deviation (q p : B → ℝ≥0) : ℝ := ∑ b, ((normalizeMass q b:ℝ)-normalizeMass p b)^2

theorem variance {w : X → ℝ≥0} {y : X → B → ℝ≥0} {q : B → ℝ≥0}
    (h : q = ∑ x, w x • y x) (hq : massTotal q ≠ 0) :
    (∑ x, (weights w y q x:ℝ)*precision (y x))-precision q =
      ∑ x, (weights w y q x:ℝ)*deviation (y x) q := by
  obtain ⟨hm,hc⟩ := calibrated h hq
  have hm' : ∑ x, (weights w y q x:ℝ) = 1 := by exact_mod_cast hm
  simp only [precision,deviation,mul_sum]
  rw [sum_comm,← sum_sub_distrib]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro b _
  have hc' : (∑ x, (weights w y q x:ℝ)*normalizeMass (y x) b) = normalizeMass q b := by exact_mod_cast hc b
  have he (x : X) : (weights w y q x:ℝ) * ((normalizeMass (y x) b:ℝ)-normalizeMass q b)^2 =
      (weights w y q x:ℝ) * (normalizeMass (y x) b:ℝ)^2 -
        ((weights w y q x:ℝ)*normalizeMass (y x) b)*(2*normalizeMass q b) +
        (weights w y q x:ℝ) * (normalizeMass q b:ℝ)^2 := by ring
  simp only [he,sum_add_distrib,sum_sub_distrib,← sum_mul,hc',hm']
  ring

theorem strict_gain {w : X → ℝ≥0} {y : X → B → ℝ≥0} {q : B → ℝ≥0}
    (h : q = ∑ x, w x • y x) (hq : massTotal q ≠ 0) :
    precision q < ∑ x, (weights w y q x:ℝ)*precision (y x) ↔
    ∃ x, 0 < weights w y q x ∧ normalizeMass (y x) ≠ normalizeMass q := by
  rw [← sub_pos,variance h hq]
  have hn x : 0 ≤ deviation (y x) q := sum_nonneg fun _ _ => sq_nonneg _
  have hf x : 0 ≤ (weights w y q x:ℝ)*deviation (y x) q :=
    mul_nonneg (weights _ _ _ _).coe_nonneg (hn x)
  constructor
  · intro hp
    by_contra! hno
    have hh (x : X) : (weights w y q x:ℝ)*deviation (y x) q = 0 := by
      by_cases h0 : weights w y q x = 0
      · simp [h0]
      simp [deviation,hno x (pos_of_ne_zero h0)]
    simp [hh] at hp
  rintro ⟨x,hx,he⟩
  apply sum_pos' (fun a _ => hf a)
  refine ⟨x,mem_univ _,mul_pos (by exact_mod_cast hx) ?_⟩
  obtain ⟨b,hb⟩ := Function.ne_iff.mp he
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨b,mem_univ _,sq_pos_of_ne_zero
    (sub_ne_zero.mpr (by exact_mod_cast hb))⟩
end Response.QRS
#print axioms Response.QRS.strict_gain
