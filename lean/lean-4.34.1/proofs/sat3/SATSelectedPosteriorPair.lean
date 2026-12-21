module

public import SATSelectedHighCuts
@[expose] public section

/-! The two orientations of the tilted star give a joint law for a stationary posterior. -/

noncomputable section
namespace Response.SATSign
open MeasureTheory
open Response.ER (UnitInterval Law)
open Response.SAT
open scoped MeasureTheory

private theorem report_two_orientations (a b : UnitInterval) :
    (report a b).val + (report b a).val ≤ 1 := by
  let w := a.val+b.val-a.val*b.val
  have hw : 0 ≤ w := (alive a b).property.1
  change (1-a.val)*b.val/w+(1-b.val)*a.val/(b.val+a.val-b.val*a.val) ≤ 1
  rw [show b.val+a.val-b.val*a.val = w by unfold w; ring, ← add_div]
  rcases hw.eq_or_lt with h | h
  · rw [← h, div_zero]
    norm_num
  · apply (div_le_one h).mpr
    have hab := mul_nonneg a.property.1 b.property.1
    unfold w
    nlinarith only [hab]

private def reportPair (p : Input × Input) : UnitInterval × UnitInterval :=
  (report p.1.2 p.2.2, report p.2.2 p.1.2)

private theorem reportPair_meas : Measurable reportPair :=
  (report_meas.comp ((measurable_snd.comp measurable_fst).prodMk
    (measurable_snd.comp measurable_snd))).prodMk
    (report_meas.comp ((measurable_snd.comp measurable_snd).prodMk
      (measurable_snd.comp measurable_fst)))

/-- The two orientations are both evaluated on one tilted Poisson star. -/
def posteriorPairLaw (d : ℝ) (ν : ChannelLaw) : Measure (UnitInterval × UnitInterval) :=
  (byWeight (stars d ν) like).map reportPair

theorem posteriorPairLaw_probability {d : ℝ} {ν : ChannelLaw} {ρ : Law}
    (hcal : Calibrated ρ ν) (hreg : Regular ρ) : IsProbabilityMeasure (posteriorPairLaw d ν) := by
  have h := (normalized hcal (hreg.positive d)).measure_univ
  unfold tilted at h
  rw [Measure.map_apply send_meas MeasurableSet.univ, Set.preimage_univ] at h
  constructor
  unfold posteriorPairLaw
  rwa [Measure.map_apply reportPair_meas MeasurableSet.univ, Set.preimage_univ]

theorem posteriorPairLaw_triangle (d : ℝ) (ν : ChannelLaw) :
    ∀ᵐ p ∂posteriorPairLaw d ν, p.1.val+p.2.val ≤ 1 := by
  unfold posteriorPairLaw
  rw [ae_map_iff reportPair_meas.aemeasurable (measurableSet_le (by fun_prop) measurable_const)]
  exact .of_forall fun p => report_two_orientations p.1.2 p.2.2

private theorem like_swap (p : Input × Input) : like p.swap = like p := by
  unfold like applyVal after before alive W
  congr 1 <;> simp only [Prod.swap] <;> ring

/-- The two marginals agree with the posterior of the stationary channel. -/
theorem posteriorPairLaw_moments {d : ℝ} {ν : ChannelLaw} {ρ : Law}
    (hcal : Calibrated ρ ν) (hreg : Regular ρ) (hfix : ν = transform d ν) (k : ℕ) :
    (∫ p, p.1.val^k ∂posteriorPairLaw d ν) = mixed ν k 0 ∧
      (∫ p, p.2.val^k ∂posteriorPairLaw d ν) = mixed ν k 0 := by
  have hg : Measurable (mono k 0) := by unfold mono; fun_prop
  have h := transform_mean hcal (hreg.positive d) hg
  rw [← hfix] at h
  have he (p : Input × Input) : mono k 0 (send p) = (report p.1.2 p.2.2).val^k := by
    simp only [mono, send, after, before, Function.uncurry, pow_zero, mul_one]
  have hF : Measurable (fun p : UnitInterval × UnitInterval => p.1.val^k) := by fun_prop
  have hG : Measurable (fun p : UnitInterval × UnitInterval => p.2.val^k) := by fun_prop
  unfold posteriorPairLaw
  rw [integral_map reportPair_meas.aemeasurable hF.aestronglyMeasurable,
    integral_map reportPair_meas.aemeasurable hG.aestronglyMeasurable]
  simp only [weighted _ like_meas like_nn, reportPair, he, mixed] at h ⊢
  refine ⟨h.symm, ?_⟩
  have hswap : MeasurePreserving Prod.swap (stars d ν) (stars d ν) := Measure.measurePreserving_swap
  have hS := hswap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding
    (fun p : Input × Input => like p * (report p.1.2 p.2.2).val^k)
  change (∫ p : Input × Input, like p.swap * (report p.2.2 p.1.2).val^k ∂stars d ν) =
    (∫ p : Input × Input, like p * (report p.1.2 p.2.2).val^k ∂stars d ν) at hS
  simp_rw [like_swap] at hS
  exact hS.trans h.symm

end Response.SATSign
