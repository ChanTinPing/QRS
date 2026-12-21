module

public import SATEnergyBitForecast
public import SATEnergyLocalComparison
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
@[expose] public section

/-! Product coding of the two labels and an ε-protected predictor of
the four bits. Independence of the labels need not be assumed. -/
noncomputable section
open scoped Classical Topology ENNReal
open Finset MeasureTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal
variable {d : ℕ}
set_option maxHeartbeats 650000

abbrev Guess (d : ℕ) := Forecast (BareCodes d) (Bool × Bool)
abbrev Split (d : ℕ) := VLabel d × CLabel d

def grouped (j : L d) : Split d × Bool × Bool :=
  ((tag false j,tag true j),j.2.2)
def foldLabel (u : Split d) : BareCodes d := fun k => (u.1.2 k,u.2 k)

theorem grouped_inj : Function.Injective (grouped (d:=d)) := by
  let inv (u : Split d × Bool × Bool) : L d := (u.1.1.1,foldLabel u.1,u.2)
  have hh : Function.LeftInverse inv grouped := fun j => rfl
  exact hh.injective

theorem tag_norm (d : ℕ) (s : Bool) : ∑' y,tagMass (d:=d) s y = 1 := by
  let _ := portProb d
  have hs {Y : Type} [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y]
      (r : L d → Y) : (∑' y,signedActualEdgeLaw d {j | r j = y}) = 1 := by
    have hr : Measurable r := measurable_of_countable _
    have hp : (∑' y,((signedActualEdgeLaw d).map r) {y}) = ((signedActualEdgeLaw d).map r) Set.univ := by
      simpa only [mul_one,one_mul,lintegral_one] using
        (lintegral_countable' (μ:=(signedActualEdgeLaw d).map r) (fun _ : Y => 1)).symm
    simp_rw [Measure.map_apply hr (measurableSet_singleton _)] at hp
    rw [Measure.map_apply hr MeasurableSet.univ,Set.preimage_univ,measure_univ] at hp
    exact hp
  cases s
  · exact hs (Y:=VLabel d) (tag false)
  · exact hs (Y:=CLabel d) (tag true)

def offer (b : Guess d) (ε : ℝ) (j : L d) : ℝ≥0∞ :=
  tagMass (d:=d) false (tag false j) * tagMass (d:=d) true (tag true j) *
    ENNReal.ofReal (b.p j.2.1 j.2.2 + ε)

theorem offer_total (b : Guess d) (ε : ℝ) (he : 0 < ε) :
    (∑' j, offer b ε j) ≤ ENNReal.ofReal (1+4*ε) := by
  let f (p : Split d × Bool × Bool) :=
    tagMass (d:=d) false p.1.1 * tagMass (d:=d) true p.1.2 *
      ENNReal.ofReal (b.p (foldLabel p.1) p.2 + ε)
  refine ((_root_.tsum_comp_le_tsum_of_injective (α := ENNReal)) grouped_inj f).trans ?_
  rw [(_root_.tsum_prod' (α := ENNReal))]
  have ht (u : Split d) : (∑' i,f (u,i)) ≤
      tagMass (d:=d) false u.1 * tagMass (d:=d) true u.2 * ENNReal.ofReal (1+4*ε) := by
    unfold f
    dsimp only
    rw [ENNReal.tsum_mul_left,tsum_fintype,←ENNReal.ofReal_sum_of_nonneg
      (fun i _ => add_nonneg (b.nn _ i) he.le),sum_add_distrib]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
    simpa using add_le_add_left (b.top (foldLabel u)) (4*ε)
  refine ((_root_.tsum_le_tsum (α := ENNReal)) ht).trans_eq ?_
  rw [ENNReal.tsum_mul_right,(_root_.tsum_prod' (α := ENNReal))]
  have hv : (∑' a : VLabel d,tagMass (d:=d) false a) = 1 := tag_norm d false
  have hc : (∑' a : CLabel d,tagMass (d:=d) true a) = 1 := tag_norm d true
  simp only [ENNReal.tsum_mul_left,hc,mul_one,hv,one_mul]

theorem live_tag (s : Bool) (j : L d) :
    portPrior j ≤ (tagMass (d:=d) s (tag s j)).toReal := by
  let _ := portProb d
  exact measureReal_mono (Set.singleton_subset_iff.mpr rfl : {j} ⊆ {k | tag s k = tag s j})

theorem offer_single (b : Guess d) (ε : ℝ) (he : 0 < ε) (j : L d) :
    portPrior j * (hiddenPrice j + log (b.p j.2.1 j.2.2 + ε) + 1) ≤ (offer b ε j).toReal := by
  rcases (show 0 ≤ portPrior j from measureReal_nonneg).eq_or_lt with h|h
  · rw [←h,zero_mul]; exact ENNReal.toReal_nonneg
  have h₁ := h.trans_le (live_tag false j)
  have h₂ := h.trans_le (live_tag true j)
  have h₃ := add_pos_of_nonneg_of_pos (b.nn j.2.1 j.2.2) he
  rw [offer,ENNReal.toReal_mul,ENNReal.toReal_mul, ENNReal.toReal_ofReal h₃.le]
  apply (le_div_iff₀' h).mp
  have h₄ := Real.log_le_sub_one_of_pos (div_pos (mul_pos (mul_pos h₁ h₂) h₃) h)
  rw [log_div (mul_pos (mul_pos h₁ h₂) h₃).ne' h.ne',
      log_mul (mul_pos h₁ h₂).ne' h₃.ne',log_mul h₁.ne' h₂.ne'] at h₄
  unfold hiddenPrice tagLog
  linarith only [h₄]

#print axioms offer_single
#print axioms offer_total
end Response.SATModel.ReverseReport.Cavity
