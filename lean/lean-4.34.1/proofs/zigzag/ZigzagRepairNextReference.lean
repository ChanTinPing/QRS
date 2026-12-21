module

public import ZigzagRepairNextLoss
@[expose] public section

/-! Compare observations on an arbitrary graph law to the law with
the first template forced proper and all other edges fair. This
allows an arbitrary filter on candidate blocks, such as at most one hole. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {P : Finset (Block n)} {L : Block n → Prop} {μ : Graph n → ℝ}

def reference (P : Finset (Block n)) := patchDensity P ∅ 0 0 0

theorem reference_eq (P : Finset (Block n)) (X : Graph n) :
    reference P X = 2^(internal P).card * Zigzag.miss (internal P) X := by
  have pure (G : Graph n) : patchTerm P ∅ 0 0 0 G = Zigzag.miss (internal P) G := by
    simp [patchTerm_eq,patchWeight,sparseWeight,Zigzag.miss]
  have total : singleMass P ∅ 0 0 0 = 1/(2:ℝ)^(internal P).card := by
    rw [← patchTerm_mean,finiteMean]
    simp_rw [pure]
    rw [mass_miss (internal_legal P)]
    field_simp
  rw [reference,patchDensity,pure,total]
  field_simp

theorem reference_miss (P : Finset (Block n)) (U : Block n) :
    finiteMean (fun X => reference P X * Zigzag.miss (inside U) X) =
      1/(2:ℝ)^(inside U \ internal P).card := by
  simp only [finiteMean,reference_eq,mul_assoc,miss_union,← mul_sum]
  rw [mass_miss (union_subset (internal_legal P) (inside_subset U))]
  have e : (internal P ∪ inside U).card = (internal P).card + (inside U \ internal P).card := by
    have h := card_union_add_card_inter (inside U) (internal P)
    rw [union_comm] at h
    have h' := card_sdiff_add_card_inter (inside U) (internal P)
    omega
  rw [e,pow_add]
  field_simp

structure Input (P : Finset (Block n)) (L : Block n → Prop) (μ : Graph n → ℝ) : Prop where
  nn : ∀ X, 0 ≤ μ X
  absent : ∀ U, L U → (∑ X, μ X * Zigzag.miss (inside U) X) ≤
    2/(2:ℝ)^(inside U \ internal P).card

def compares (P : Finset (Block n)) (μ : Graph n → ℝ) (f g : Graph n → ℝ) :=
  (∑ X, μ X * f X) ≤ 2 * finiteMean (fun X => reference P X * g X)

theorem compares.sum {I : Type} (S : Finset I) (f g : I → Graph n → ℝ)
    (h : ∀ i ∈ S, compares P μ (f i) (g i)) :
    compares P μ (fun X => ∑ i ∈ S, f i X) (fun X => ∑ i ∈ S, g i X) := by
  unfold compares finiteMean
  simp only [mul_sum]
  rw [sum_comm,sum_comm (s:=univ) (t:=S),sum_div,mul_sum]
  exact sum_le_sum h

theorem compares.add {f g a d : Graph n → ℝ} (h : compares P μ f g) (k : compares P μ a d) :
    compares P μ (fun X => f X + a X) (fun X => g X + d X) := by
  simp only [compares,finiteMean,mul_add,sum_add_distrib,add_div] at *
  exact add_le_add h k

theorem Input.test (h : Input P L μ) (S : Finset (Block n)) :
    compares P μ (countIn (S.filter L)) (countIn S) := by
  have f (X : Graph n) : countIn (S.filter L) X =
      ∑ U ∈ S, if L U then Zigzag.miss (inside U) X else 0 := by rw [← sum_filter]; rfl
  simp_rw [show countIn (S.filter L) = _ from funext f]
  apply compares.sum S (fun U X => if L U then Zigzag.miss (inside U) X else 0)
    (fun U X => Zigzag.miss (inside U) X)
  intro U _
  unfold compares
  rw [reference_miss]
  by_cases ok : L U
  · simp only [ite_eq_left ok,mul_one_div]
    exact h.absent U ok
  simp only [ite_eq_right ok,mul_zero,sum_const_zero]
  positivity

end Witness

end Response.Zigzag.Replica.FibreRepair
