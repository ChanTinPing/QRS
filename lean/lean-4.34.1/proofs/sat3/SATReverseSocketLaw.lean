module

public import SATReverseCoupling
public import Mathlib.Data.Fintype.Basic
@[expose] public section

open scoped BigOperators

namespace Response.SATModel.ReverseReport
open Finset

noncomputable section

def bitMass (x : ℝ) (i : Bool) : ℝ := if i then x else 1-x

/-- Edge law before averaging over either bare half; the banned pair is
discarded, without tilting the bare tree itself. -/
def socketBitLaw (x y : ℝ) (i j : Bool) : ℝ :=
  if i && j then 0 else bitMass x i * bitMass y j * compat x y

theorem socketBitLaw_total {x y : ℝ} (h : 1-x*y ≠ 0) :
    (∑ i : Bool, ∑ j : Bool, socketBitLaw x y i j) = 1 := by
  simp [Fintype.univ_bool,socketBitLaw,bitMass,compat]
  field_simp [h]; ring

theorem socketBitLaw_active {x y : ℝ} {i j : Bool} (hij : (i && j) = false) :
    socketBitLaw x y i j = bitMass x i * bitMass y j * compat x y := by
  simp [socketBitLaw,hij]

variable {A Y : Type*} [Fintype A] [Fintype Y]

def reverseBitTotal (u y : Y → ℝ) (j : Bool) : ℝ :=
  ∑ e, u e * bitMass (y e) j

def reverseBitWeight (u y : Y → ℝ) (j : Bool) (e : Y) : ℝ :=
  (u e * bitMass (y e) j) / reverseBitTotal u y j

theorem reverseBitWeight_unit (u y : Y → ℝ) (j : Bool)
    (hp : reverseBitTotal u y j ≠ 0) :
    ∑ e, reverseBitWeight u y j e = 1 := by
  unfold reverseBitWeight
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul]
  exact mul_inv_cancel₀ hp

def forwardRaw (w x : A → ℝ) (u y : Y → ℝ) (i j : Bool) (a : A) : ℝ :=
  ∑ e, w a * u e * socketBitLaw (x a) (y e) i j

def cavityBitWeight (w x : A → ℝ) (i : Bool) (a : A) : ℝ :=
  w a * bitMass (x a) i

omit [Fintype A] in
theorem forwardRaw_factor (w x : A → ℝ) (u y : Y → ℝ) (i j : Bool)
    (hij : (i && j) = false) (hp : reverseBitTotal u y j ≠ 0) (a : A) :
    forwardRaw w x u y i j a =
      reverseBitTotal u y j *
        (cavityBitWeight w x i a * meanCompat (reverseBitWeight u y j) y (x a)) := by
  unfold forwardRaw cavityBitWeight meanCompat
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro e he
  rw [socketBitLaw_active hij,reverseBitWeight]
  field_simp [hp]

/-- Conditioning on a legal displayed pair of bits applies exactly
the reverse-bit-weighted reciprocal compatibility to the *already*
forward-bit cavity law, followed by one normalization. Neither
finite-label expectation nor compatibility changes the choice of bits
in this identity. -/
theorem forward_conditional_prices (w x : A → ℝ) (u y : Y → ℝ) (i j : Bool)
    (hij : (i && j) = false) (hp : reverseBitTotal u y j ≠ 0) (a : A) :
    forwardRaw w x u y i j a / (∑ b, forwardRaw w x u y i j b) =
      (cavityBitWeight w x i a * meanCompat (reverseBitWeight u y j) y (x a)) /
        (∑ b, cavityBitWeight w x i b * meanCompat (reverseBitWeight u y j) y (x b)) := by
  simp_rw [forwardRaw_factor w x u y i j hij hp, ← mul_sum]
  exact mul_div_mul_left _ _ hp

end
end Response.SATModel.ReverseReport

#print axioms Response.SATModel.ReverseReport.forward_conditional_prices
