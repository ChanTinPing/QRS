module

public import ZigzagPosMomBackTag
@[expose] public section

/-! A uniform reverse log-ratio on one placement. The edge error
may be polylogarithmic, since the truncation pays on scale √S. -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair
open Residue

namespace CountGate
variable {x b k : ℕ → ℕ} {δ ε : ℝ} {Z Θ : ℕ → ℝ}

theorem reverse_cost (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (hz : OrderAt x Z (-δ)) (he : OrderAt x Θ (-1)) (hi : δ < 1) (ep : 0 < ε) :
    ∀ᶠ i in atTop,
      shiftCost (x i) (b i) (topTilt (x i) (k i) (b i)) (Z i) (Θ i)+2 ≤
        ε*scale (x i) (b i) (k i) := by
  have X := OrderAt.base h.large
  have C := OrderAt.fixed h.large (show (0:ℝ)<2 by norm_num)
  have u := edgeCap_order h (topTilt_order h hk)
  have v := edgeCap_order h hz
  have a := (((C.mul X).mul h.small).mul u)
  have c := (X.nat 2).mul (u.mul (he.add (C.mul v) h.large))
  have lim := ((a.add c h.large).add C h.large).smaller
    ((OrderAt.fixed h.large ep).mul (scale_order h hk)) h.large (by
      simp only [max_def]
      split_ifs <;> norm_num at *
      linarith)
  exact lim.mono fun _ q => q.le

set_option maxHeartbeats 1100000 in
theorem reverse_ratio (h : Peak x b (1+δ)) (hk : OrderAt x (fun i => (k i:ℝ)) 1)
    (hz : OrderAt x Z (-δ)) (he : OrderAt x Θ (-1)) (lo : 1/3 < δ) (hi : δ < 1) (ep : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (m : Mark (x i) (b i)),
      let β := topTilt (x i) (k i) (b i)
      let γ := reverseTag β m.tag
      Layout true m.forced m.field m.tag (Z i) (Θ i) →
      forceCount (b i) m.forced = k i →
      (∀ j, 0 ≤ γ j ∧ probTag γ j+β ≤ Z i) →
      (k i:ℝ)-driftCap (x i) ≤ fairIntensity (probTag γ) →
      -β*expected (x i) (b i)+log (rawMass true m.forced m.field γ) ≤
        -(topPoissonMean (x i) (k i) (b i))/2+ε*scale (x i) (b i) (k i)+
        log (rawMass true m.forced m.field m.tag) := by
  have ee : 0 < ε/2 := by positivity
  have pm := taggedEnvelope_formula_window h hz he (by linarith) (by linarith)
    (by linarith) (by linarith) (by norm_num : (0:ℝ)<2) zero_lt_one
  filter_upwards [peak_geometry h,hz.pos,he.pos,pm,drift_lower_window h hk hz lo ee,
    reverse_cost h hk hz he hi ee] with i geo zp en pm drift cost m
  intro β γ a count tg low
  have bn : 0 ≤ β := tilt_nn ..
  have gn (j) := (tg j).1
  have cap (j) : probTag γ j ≤ Z i := (le_add_of_nonneg_right bn).trans (tg j).2
  have approx (g : Label (x i) (b i) → ℝ) (g' : ∀ U, 0 ≤ g U ∧ probTag g U ≤ Z i) :
      |log (rawMass true m.forced m.field g)-taggedEffectiveExponent m.forced m.field g| ≤ 1 :=
    (pm m.forced a.legal a.size _ (by push_cast; rfl) a.degree _ g a.field g').1
  have edge := shift_error a.legal a.size (by omega) geo.2.2.1.le bn zp.le en.le a.field gn
    (fun j => (tg j).2)
  have id : (fun j => γ j+β) = m.tag := by funext j; unfold γ reverseTag;ring
  rw [id,count] at edge
  have jn : 0 ≤ fairIntensity (probTag γ) := by
    unfold fairIntensity fairTagged
    exact sum_nonneg fun j _ => div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr
      (neg_nonpos.mpr (gn j)))) (by positivity)
  have dr := drift _ jn (fairIntensity_le _ cap geo.2.2.1.le zp.le) low
  have f := (abs_le.mp (approx γ (fun j => ⟨gn j,cap j⟩))).2
  have p := (abs_le.mp (approx _ a.tag)).1
  linarith only [dr,f,p,(abs_le.mp edge).1,cost]

#print axioms reverse_ratio
end CountGate

end Response.Zigzag.Replica.FibreRepair
