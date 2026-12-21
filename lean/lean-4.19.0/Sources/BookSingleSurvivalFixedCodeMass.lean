module

public import BookSingleSurvivalEncodedBudget
public import BookSingleSurvivalFirstKeep
@[expose] public section

/-! # Calibrated fixed-code mass in the true positivity rectangle -/
namespace JSP960.BookSingleSurvival.FixedCodeMass
open MeasureTheory Set
open JSP960.RemovalProcess JSP960.TerminalInvariants
open Catalog PreparedWitness PreparedCalibration PathLayout
open LayoutDegrees WitnessTilt OffPathEnvelope OffPathTiming
open ConcreteBlocks FirstKeep Replay ContinuousConditioning
open scoped ENNReal BigOperators
universe u
noncomputable section

variable {Root : Type u} [Fintype Root] [DecidableEq Root]
variable {g : Graph} {os : List Offer} {L : Nat}
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq (Address Root g os L) := Classical.decEq _
local instance (X : Layout Root os L) (f : Root → Finset (HostEdge g)) :
  Fintype (Opps X f) := Fintype.ofFinite _
local instance (X : Layout Root os L) (f : Root → Finset (HostEdge g)) :
  DecidableEq (Opps X f) := Classical.decEq _

def localK (D : ℝ) (j : ℕ) := ENNReal.ofReal ((scale D)^3 * (2:ℝ)^j)

theorem positive_prepared_code_mass
    (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (tags : List Root) (fuel : ℕ) (hCap : fuel ≤ L+1) (cutoff : ℝ) {D : ℝ}
    (hD : 0 < D)
    (hLegal : ∀ i : Ind X, X.clock focus i ∈ Catalog.catalog (X.clock focus i).1)
    (hCal : SiteCalibrated X focus D fuel)
    (hKeep : ∀ i : Owner Root os, ENNReal.ofReal ((3:ℝ)/4) ≤
      law (g:=g) (L:=L) i (blockKeep tags focus (fuel-1) cutoff i)) :
    afterAll (fun i : Owner Root os => law (g:=g) (L:=L) i)
      (blockKeep tags focus (fuel-1) cutoff)
      (Shape.conditioningWitness (prepared X focus fuel hCap)).event ≤
      timingBound D (localK D (X.lenStem+X.lenLeft+X.lenRight))
        X.lenStem X.lenLeft X.lenRight / (ENNReal.ofReal ((3:ℝ)/4))^2 := by
  classical
  let W := prepared X focus fuel hCap
  let ret := blockKeep (os:=os) (L:=L) tags focus (fuel-1) cutoff
  have hn : (0:ℝ≥0∞) < ENNReal.ofReal ((3:ℝ)/4) :=
    ENNReal.ofReal_pos.mpr (by norm_num)
  have hp (i : Owner Root os) : law (g:=g) (L:=L) i (ret i) ≠ 0 :=
    (hn.trans_le (hKeep i)).ne'
  have hb : ENNReal.ofReal ((3:ℝ)/4) ≤ 1 := by norm_num
  have hW : Shape.Calibrated W D (localK D (X.lenStem+X.lenLeft+X.lenRight)) :=
    prepared_calibrated X focus hD.le fuel hCap hLegal hCal
  exact Shape.conditioned_mass_le W hD _ hW ret hp _ hb (fun i _ => hKeep i)

theorem timing_toReal {D : ℝ} (hD : 0 < D) (a b c : Nat) :
    (timingBound D (localK D (a+b+c)) a b c / (ENNReal.ofReal ((3:ℝ)/4))^2).toReal =
      ((scale D)^3 * (2*WitnessMass.timeBudget D)^(a+b+c)) /
        ((3:ℝ)/4)^2 / ((a.factorial:ℝ) * (b.factorial:ℝ) * (c.factorial:ℝ)) := by
  have hK : 0 ≤ (scale D)^3 * (2:ℝ)^(a+b+c) :=
    mul_nonneg (pow_nonneg (scale_pos hD.le).le _) (by positivity)
  have hT := AnnealedBudget.timeBudget_nonneg hD
  unfold timingBound localK
  rw [ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by norm_num : 0 ≤ (3:ℝ)/4)]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal hK,ENNReal.toReal_ofReal hT,mul_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem positive_prepared_code_mass_real
    (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (tags : List Root) (fuel : ℕ) (hCap : fuel ≤ L+1) (cutoff : ℝ) {D : ℝ}
    (hD : 0 < D)
    (hLegal : ∀ i : Ind X, X.clock focus i ∈ Catalog.catalog (X.clock focus i).1)
    (hCal : SiteCalibrated X focus D fuel)
    (hKeep : ∀ i : Owner Root os, ENNReal.ofReal ((3:ℝ)/4) ≤
      law (g:=g) (L:=L) i (blockKeep tags focus (fuel-1) cutoff i)) :
    (afterAll (fun i : Owner Root os => law (g:=g) (L:=L) i)
      (blockKeep tags focus (fuel-1) cutoff)
      (Shape.conditioningWitness (prepared X focus fuel hCap)).event).toReal ≤
      ((scale D)^3 * (2*WitnessMass.timeBudget D)^(X.lenStem+X.lenLeft+X.lenRight)) /
        ((3:ℝ)/4)^2 /
        (((X.lenStem.factorial):ℝ) * ((X.lenLeft.factorial):ℝ) * ((X.lenRight.factorial):ℝ)) := by
  have hp (n : Nat) : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  have hK : localK D (X.lenStem+X.lenLeft+X.lenRight) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hT : ENNReal.ofReal (WitnessMass.timeBudget D) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hNZ : (ENNReal.ofReal ((3:ℝ)/4))^2 ≠ 0 :=
    pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hf : timingBound D (localK D (X.lenStem+X.lenLeft+X.lenRight))
        X.lenStem X.lenLeft X.lenRight / (ENNReal.ofReal ((3:ℝ)/4))^2 ≠ ⊤ := by
    unfold timingBound
    rw [ENNReal.div_eq_inv_mul]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hNZ)
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hK (ENNReal.pow_ne_top hT))
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (hp _))
          (ENNReal.inv_ne_top.mpr (hp _))) (ENNReal.inv_ne_top.mpr (hp _))))
  have h := ENNReal.toReal_mono hf
    (positive_prepared_code_mass X focus tags fuel hCap cutoff hD hLegal hCal hKeep)
  rwa [timing_toReal hD] at h

end
end JSP960.BookSingleSurvival.FixedCodeMass

