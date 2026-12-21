module

public import ZigzagRepairNextGeometry
@[expose] public section

/-! The one-sided test consists of a forbidden middle cell, a large
cell with at least two outsiders, and a budget for single outsiders. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

namespace Witness

variable {P : Finset (Block n)} {g m : ℕ} {D θ β : ℝ}

structure Shape (P : Finset (Block n)) (b g : ℕ) : Prop where
  dis : (P : Set (Block n)).PairwiseDisjoint id
  size : P.card ≤ n
  cap : ∀ A ∈ P, A.card ≤ b
  gap : ∀ A ∈ P, b ≤ A.card + g

def interval (b g : ℕ) := (range (b+1)).filter (fun u => b ≤ u+g)

def options (b g : ℕ) := ((range (b+1)) ×ˢ (range (b+1))).filter
  (fun p => 2 ≤ p.2 ∧ 4*b < 5*p.1 ∧ b ≤ p.1+p.2+g)

def middle (P : Finset (Block n)) (b g m : ℕ) (X : Graph n) : ℝ :=
  ∑ u ∈ interval b g, countIn (middleSets P u b m) X

def many (P : Finset (Block n)) (b g : ℕ) (X : Graph n) : ℝ :=
  ∑ A ∈ P, ∑ p ∈ options b g, countIn (nearSets A p.1 p.2) X

def single (P : Finset (Block n)) (X : Graph n) : ℝ :=
  ∑ A ∈ P, (countIn (nearSets A A.card 1) X + countIn (nearSets A (A.card-1) 1) X)

theorem sum_mean {I : Type} (S : Finset I) (p : Graph n → ℝ) (f : I → Graph n → ℝ)
    {c : ℝ} (h : ∀ i ∈ S, finiteMean (fun X => p X * f i X) ≤ c) :
    finiteMean (fun X => p X * ∑ i ∈ S, f i X) ≤ S.card * c := by
  unfold finiteMean
  simp only [mul_sum]
  rw [sum_comm,sum_div,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum h

theorem middle_bound (V : Block n) (c : ℕ) (ht : 0 ≤ θ) (hp : 0 ≤ β)
    (h : Geometry n b g m D) (s : Shape P b g) :
    finiteMean (fun X => patchDensity P V c θ β X * middle P b g m X) ≤ 1/D := by
  have dp := h.dp
  have card : (interval b g).card ≤ b+1 := (card_filter_le _ _).trans_eq (card_range _)
  have e (u : ℕ) (hu : u ∈ interval b g) :
      finiteMean (fun X => patchDensity P V c θ β X * countIn (middleSets P u b m) X) ≤ 1/D^2 := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hu
    have ub : u ≤ b := Nat.le_of_lt_succ (mem_range.mp h₁)
    have un : (n:ℝ)/2 ≤ ((n-u:ℕ):ℝ) := by
      have : n ≤ 2*(n-u) := by have := h.half; omega
      exact (div_le_iff₀' (by norm_num : (0:ℝ)<2)).mpr (by exact_mod_cast this)
    have bs : (b:ℝ)^2 ≤ D := by nlinarith only [h.small,Nat.cast_nonneg (α:=ℝ) b]
    exact (middle_mean V c ht hp h.large h.root h.dyad bs un ub (by have := h.half; have := h.pos; omega)
      (by have := h.charge; omega) (by have := h.pos; have := h.gap; omega)
      s.size s.cap s.dis).trans (h.middle_rate ub h₂)
  refine (sum_mean (interval b g) (patchDensity P V c θ β)
    (fun u => countIn (middleSets P u b m)) e).trans ?_
  have h₁ : ((interval b g).card:ℝ) ≤ D := le_trans (by exact_mod_cast card :
    ((interval b g).card:ℝ) ≤ (b:ℝ)+1) h.short
  exact (mul_le_mul_of_nonneg_right h₁ (by positivity : (0:ℝ) ≤ 1/D^2)).trans_eq (by field_simp)

end Witness

end Response.Zigzag.Replica.FibreRepair
