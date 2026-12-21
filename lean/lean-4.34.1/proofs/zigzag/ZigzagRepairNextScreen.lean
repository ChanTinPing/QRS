module

public import ZigzagRepairNextReference
@[expose] public section

/-! The one-sided test on an arbitrary admissible menu. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {P : Finset (Block n)} {L : Block n → Prop} {μ : Graph n → ℝ}
  {g m : ℕ} {D : ℝ}

def filteredMiddle (L : Block n → Prop) (P : Finset (Block n)) (b g m : ℕ) (X : Graph n) :=
  ∑ u ∈ interval b g, countIn ((middleSets P u b m).filter L) X

def filteredMany (L : Block n → Prop) (P : Finset (Block n)) (b g : ℕ) (X : Graph n) :=
  ∑ A ∈ P, ∑ p ∈ options b g, countIn ((nearSets A p.1 p.2).filter L) X

def links (L : Block n → Prop) (A : Block n) (X : Graph n) :=
  countIn ((nearSets A A.card 1).filter L) X + countIn ((nearSets A (A.card-1) 1).filter L) X

def filteredSingle (L : Block n → Prop) (P : Finset (Block n)) (X : Graph n) :=
  ∑ A ∈ P, links L A X

def Screen (L : Block n → Prop) (P : Finset (Block n)) (b g m : ℕ) (D : ℝ) (X : Graph n) : Prop :=
  filteredMiddle L P b g m X < 1 ∧ filteredMany L P b g X < 1 ∧ filteredSingle L P X ≤ D^5

theorem full_screen {X : Graph n} (h : Good P b g m D X) :
    Screen (fun _ => True) P b g m D X := by
  simpa only [Screen,Good,filteredMiddle,filteredMany,filteredSingle,links,middle,many,single,
    filter_true] using h

theorem Input.screen_loss (a : Input P L μ) (h : Geometry n b g m D) (s : Shape P b g) :
    (∑ X, if Screen L P b g m D X then 0 else μ X) ≤ 8/D := by
  let M := filteredMiddle L P b g m
  let R := filteredMany L P b g
  let S := filteredSingle L P
  have hm : compares P μ M (middle P b g m) :=
    compares.sum (interval b g) (fun u => countIn ((middleSets P u b m).filter L))
      (fun u => countIn (middleSets P u b m)) (fun _ _ => a.test _)
  have hr : compares P μ R (many P b g) := by
    apply compares.sum P
      (fun A X => ∑ p ∈ options b g, countIn ((nearSets A p.1 p.2).filter L) X)
      (fun A X => ∑ p ∈ options b g, countIn (nearSets A p.1 p.2) X)
    exact fun A _ => compares.sum (options b g)
      (fun p => countIn ((nearSets A p.1 p.2).filter L)) (fun p => countIn (nearSets A p.1 p.2))
      (fun _ _ => a.test _)
  have hs : compares P μ S (single P) :=
    compares.sum P (links L) (fun A X => countIn (nearSets A A.card 1) X +
      countIn (nearSets A (A.card-1) 1) X) (fun A _ => (a.test _).add (a.test _))
  have dp := h.dp
  have point (X : Graph n) :
      (if Screen L P b g m D X then 0 else μ X) ≤ μ X*M X+μ X*R X+μ X*S X/D^5 := by
    have nn := a.nn X
    have t : 0 ≤ M X := sum_nonneg fun _ _ => count_nn _ _
    have u : 0 ≤ R X := sum_nonneg fun _ _ => sum_nonneg fun _ _ => count_nn _ _
    have v : 0 ≤ S X := sum_nonneg fun _ _ => add_nonneg (count_nn _ _) (count_nn _ _)
    have ml := mul_nonneg nn t
    have mr := mul_nonneg nn u
    have ms := div_nonneg (mul_nonneg nn v) (pow_nonneg dp.le 5)
    split
    · exact add_nonneg (add_nonneg ml mr) ms
    rename_i bad
    by_cases l : M X < 1
    · by_cases r : R X < 1
      · have e : D^5 < S X := not_le.mp fun e => bad ⟨l,r,e⟩
        exact ((le_div_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left e.le nn)).trans
          (le_add_of_nonneg_left (add_nonneg ml mr))
      exact ((le_mul_of_one_le_right nn (not_lt.mp r)).trans
        (le_add_of_nonneg_left ml)).trans (le_add_of_nonneg_right ms)
    exact ((le_mul_of_one_le_right nn (not_lt.mp l)).trans
      (le_add_of_nonneg_right mr)).trans (le_add_of_nonneg_right ms)
  refine (sum_le_sum (fun X _ => point X)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← sum_div]
  unfold compares at hm hr hs
  have e₁ := hm.trans (mul_le_mul_of_nonneg_left (middle_bound ∅ 0 le_rfl le_rfl h s) (by norm_num))
  have e₂ := hr.trans (mul_le_mul_of_nonneg_left (many_bound ∅ 0 le_rfl le_rfl h s) (by norm_num))
  have e₃ := hs.trans (mul_le_mul_of_nonneg_left (single_bound ∅ 0 le_rfl le_rfl h s) (by norm_num))
  refine (add_le_add (add_le_add e₁ e₂) (div_le_div_of_nonneg_right e₃ (by positivity))).trans ?_
  field_simp
  nlinarith [h.one]

#print axioms Input.screen_loss
end Witness

end Response.Zigzag.Replica.FibreRepair
