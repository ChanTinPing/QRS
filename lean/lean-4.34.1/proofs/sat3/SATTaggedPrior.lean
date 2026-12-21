module

public import SATTaggedBase
@[expose] public section

/-! Integer upper bound for each profile's constant prior term, including
signed coefficients. No replacement of the selected prior by its proxy. -/
namespace Response.SATSign.Tagged.Packing
open Response.SAT Finset
open Response.SATModel.Boundary (in_box)
local notation "refPrior" => Response.SATModel.Boundary.prior

def anchor₁ : ℕ → ℕ
  | 0 => 10^10
  | k+1 => SATModel.Field.Mesh.left k

def anchor₂ : ℕ → ℕ
  | 0 => 10^10
  | k+1 => SATModel.Field.Mesh.right k

theorem paid_anchor (i : ℕ) (hi : i < 34) :
    (anchor₁ i:ℝ)^2 ≤ 10^20*(lawMoment refPrior i)^2 ∧
    10^20*(lawMoment refPrior i)^2 ≤ (anchor₂ i:ℝ)^2 := by
  cases i with
  | zero => norm_num [anchor₁,anchor₂,lawMoment]
  | succ i =>
    have h : (List.range 33).all (fun k => SATModel.Field.Mesh.order k == k+1) = true :=
      by decide +kernel
    simp only [List.all_eq_true,List.mem_range,beq_iff_eq] at h
    have g := SATModel.Field.Mesh.anchors in_box i
    rw [h i (by omega)] at g
    change (anchor₁ (i+1):ℝ) ≤ 10^10*lawMoment refPrior (i+1) ∧
      10^10*lawMoment refPrior (i+1) ≤ (anchor₂ (i+1):ℝ) at g
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) g.1 2
    have hq := pow_le_pow_left₀ ((Nat.cast_nonneg _).trans g.1) g.2 2
    rw [mul_pow,← pow_mul] at hp hq
    exact ⟨hp,hq⟩

def boxsum (L : List ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => boxsum L a k + L.getD k 0 * (a k)^2

theorem boxsum_eq (L : List ℕ) (a : ℕ → ℕ) (k : ℕ) :
    (boxsum L a k:ℝ) = ∑ i ∈ range k, coeff L i * (a i:ℝ)^2 := by
  induction k with
  | zero => simp [boxsum]
  | succ k ih => rw [boxsum,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,ih,sum_range_succ,coeff]

theorem paid_prior (L : List ℕ) (hl : L.length ≤ 34) :
    (boxsum L anchor₁ L.length:ℝ) ≤ 10^20 * read L (fun i => (lawMoment refPrior i)^2) ∧
    10^20 * read L (fun i => (lawMoment refPrior i)^2) ≤ (boxsum L anchor₂ L.length:ℝ) := by
  rw [boxsum_eq,boxsum_eq,read,mul_sum]
  constructor
  · refine sum_le_sum fun i hi => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (paid_anchor i ((mem_range.mp hi).trans_le hl)).1
      (by unfold coeff;positivity)
  · refine sum_le_sum fun i hi => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (paid_anchor i ((mem_range.mp hi).trans_le hl)).2
      (by unfold coeff;positivity)

def priorCheck (p : Profile) (c : ℤ) :=
  decide (p.U.length ≤ 34 ∧ p.V.length ≤ 34 ∧
    (boxsum p.U anchor₂ p.U.length:ℤ) - (boxsum p.V anchor₁ p.V.length:ℤ) ≤ 10^20*c)

theorem prior_paid (p : Profile) (c : ℤ) (hc : priorCheck p c = true) :
    p.base ≤ (c:ℝ)/p.S := by
  rw [priorCheck,decide_eq_true_eq] at hc
  have h := Int.cast_le (R:=ℝ) |>.mpr hc.2.2
  push_cast at h
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [h,(paid_prior p.U hc.1).2,(paid_prior p.V hc.2.1).1]

#print axioms prior_paid
end Response.SATSign.Tagged.Packing