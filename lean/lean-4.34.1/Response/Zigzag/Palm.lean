module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace Response.Zigzag
variable {I Ω : Type} [Fintype Ω]

structure Palm (I Ω : Type) [Fintype Ω] where
  live : Ω → Finset I
  force : I → Ω → Ω
  p : I → ℝ
  range : ∀ i, p i ∈ Set.Icc (0:ℝ) 1
  increasing : ∀ i x, live x ⊆ live (force i x)
  law : ∀ i (f : Ω → ℝ), ∑ x, (if i ∈ live x then f x else 0) =
    p i * ∑ x, f (force i x)

namespace Palm
variable (P : Palm I Ω)
def moves (i j : I) (x : Ω) := j ∈ P.live (P.force i x) ∧ j ∉ P.live x
def adj (i j : I) := ∃ x, P.moves i j x

def cov (i j : I) := P.p i * ∑ x, if P.moves i j x then (1:ℝ) else 0

theorem cov_nonneg (i j : I) : 0 ≤ P.cov i j := by
  unfold cov
  apply mul_nonneg (P.range i).1
  apply sum_nonneg
  intro x _
  split <;> norm_num

theorem cov_eq (i j : I) :
    P.cov i j = (∑ x, if i ∈ P.live x ∧ j ∈ P.live x then (1:ℝ) else 0) -
      Fintype.card Ω * P.p i * P.p j := by
  let q (x : Ω) := if j ∈ P.live x then (1:ℝ) else 0
  have h (x : Ω) : (if P.moves i j x then (1:ℝ) else 0) =
      q (P.force i x) - q x := by
    unfold q moves
    have hh := P.increasing i x
    split_ifs <;> first | norm_num; done | grind
  have he : ∑ x, q x = P.p j * Fintype.card Ω := by
    simpa only [q,sum_const,card_univ,nsmul_eq_mul,mul_one] using P.law j (fun _ => 1)
  simp only [cov,h,sum_sub_distrib,mul_sub,← P.law,he]
  have hh (x : Ω) : (if i ∈ P.live x then q x else 0) =
      (if i ∈ P.live x ∧ j ∈ P.live x then (1:ℝ) else 0) := by simp [q,ite_and]
  simp_rw [hh]
  ring

theorem cov_symm (i j : I) : P.cov i j = P.cov j i := by
  rw [cov_eq,cov_eq, mul_right_comm _ (P.p i)]
  simp only [and_comm]

def inc (f : Finset I → ℝ) (i : I) (A : Finset I) := f (insert i A) - f A

def Bound (s : Finset I) (d : I → I → ℝ) (f : Finset I → ℝ) :=
  ∀ i ∈ s, ∀ j ∈ s, j ≠ i → P.adj i j → ∀ A : Finset I, i ∉ A → j ∉ A →
    inc f i (insert j A) - inc f i A ≤ d i j
end Palm
end Response.Zigzag
