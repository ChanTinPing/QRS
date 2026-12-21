module

public import TrueFourCycleIndependentOffFreshDeepActualHostAllDials
public import TrueFourCycleIndependentOffFreshNumericSignedRelativePrice
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TerminalDegreeAdaptive JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators ENNReal Topology
noncomputable section

/-- Uniform numeric relative error for retained graphs. The number
of grouped rows grows with the whole trunk, but only linearly. -/
theorem off_native_retained_numeric_dial
    (X ζ E ρ ε : ℝ) (u : ℕ)
    (hX : 1≤X) (hζ : 0≤ζ) (hE : 0≤E) (hE1 : E≤1)
    (hEX : E≤1000*X^3*ζ) (hρ0 : 0≤ρ) (hρ : ρ≤8*X*ζ)
    (hε0 : 0≤ε) (hε : ε≤ζ) (hm : (u:ℝ)≤X)
    (hSmall : 20000*(Real.exp 1)^2*X^4*ζ≤1) :
    let δ := (1+6*ρ)*Real.exp E-1+ε
    let η := Real.exp (2*((1+2*u:ℕ):ℝ)*δ)-1+2*(ρ+ε)
    0≤δ ∧ δ≤1/2 ∧ 0≤η ∧ η≤10000*(Real.exp 1)^2*X^4*ζ ∧ η≤1 := by
  intro δ η
  let w : ℕ := 1+2*u
  have hW : (w:ℝ)≤3*X := by dsimp [w]; push_cast; linarith
  have hExp : 1≤Real.exp 1 := Real.one_le_exp (by norm_num)
  have hCo : 6300*Real.exp 1≤20000*(Real.exp 1)^2 := by nlinarith
  have hXz : 0≤X^4*ζ := by positivity
  have hPre : 2*(w:ℝ)*(1050*Real.exp 1*X^3*ζ)≤1 := by
    calc
      _ ≤ (6300*Real.exp 1)*(X^4*ζ) := by
        have hz := mul_le_mul_of_nonneg_right hW
          (show 0≤2100*Real.exp 1*X^3*ζ by positivity)
        nlinarith only [hz]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hCo hXz).trans (by linarith only [hSmall])
  obtain ⟨hδ0,hδ,hη0,hη⟩ :=
    off_fresh_numeric_signed_relative_price X ζ E ρ ε w hX hζ hE hE1 hEX hρ0 hρ hε0 hε hPre
  have hHalf : δ≤1/2 := by
    have hl := mul_le_mul_of_nonneg_left hδ (show 0≤2*(w:ℝ) by positivity)
    have hwNat : 1≤w := by
      dsimp [w]
      omega
    have hw : 1≤(w:ℝ) := by exact_mod_cast hwNat
    have hd := mul_le_mul_of_nonneg_right hw hδ0
    nlinarith only [hl,hPre,hd]
  have hηU : η≤10000*(Real.exp 1)^2*X^4*ζ := by
    refine hη.trans ?_
    have hC : 2100*(w:ℝ)*(Real.exp 1)^2+18≤10000*(Real.exp 1)^2*X := by
      have h0 := mul_le_mul_of_nonneg_right hW (show 0≤2100*(Real.exp 1)^2 by positivity)
      have h1 := mul_le_mul_of_nonneg_right hX (show 0≤(Real.exp 1)^2 by positivity)
      nlinarith [sq_nonneg (Real.exp 1-1)]
    convert mul_le_mul_of_nonneg_right hC (show 0≤X^3*ζ by positivity) using 1 <;> ring
  exact ⟨hδ0,hHalf,hη0,hηU,hηU.trans (by linarith only [hSmall,hXz,Real.exp_pos 1])⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
