module

public import SATDotNumericMeshLite
public import Mathlib.Data.Nat.BinaryRec
@[expose] public section

/-! Use a fixed denominator and binary squaring for the exponent-1593
terms of the actual selected-prior price, rather than expanding giant
numerator powers. All rounding is outward at every multiplication. -/
noncomputable section
namespace Response.SATSign.DotMoment

def powerBox (S : ℤ) (I : Box) (n : ℕ) : Box :=
  Nat.binaryRec' (motive:=fun _ => Box) ⟨S,S⟩
    (fun b _ _ last =>
      let square := last.dotMulGrid S last
      if b then square.dotMulGrid S I else square) n

/-- This interval tree certifies the actual real power, not a floating
power of the endpoints. It performs at most two fixed-scale products
per binary bit. -/
theorem powerBox_sound {S : ℤ} {I : Box} {x : ℝ} (hS : 0<S)
    (hI : I.Holds S x) (n : ℕ) : (powerBox S I n).Holds S (x^n) := by
  induction n using Nat.binaryRec' with
  | zero =>
    simp [powerBox,Box.Holds]
  | bit b n hn ih =>
    unfold powerBox
    rw [Nat.binaryRec'_eq b n hn]
    change (if b then ((powerBox S I n).dotMulGrid S (powerBox S I n)).dotMulGrid S I
      else (powerBox S I n).dotMulGrid S (powerBox S I n)).Holds S (x^(n.bit b))
    have hsq := Box.holds_dotMulGrid hS ih ih
    cases b
    · have hn' : n.bit false=n+n := by rw [Nat.bit_val]; simp; omega
      simpa only [Bool.false_eq_true,ite_false,hn',pow_add] using hsq
    · have hn' : n.bit true=n+n+1 := by rw [Nat.bit_val]; simp; omega
      have hh := Box.holds_dotMulGrid hS hsq hI
      simpa only [Bool.true_eq,ite_true,hn',pow_succ,pow_add] using hh

#print axioms powerBox_sound
end Response.SATSign.DotMoment
