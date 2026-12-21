module

public import Response.SATSign.FaceHighBlueMark
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset
open Response.ER (Law UnitInterval)
open Response.SAT

theorem highBlue_weightedRead (P : ChannelLaw) {d : ℝ} (hd : 0≤d)
    (hP : 0<highWMoment P 0) (g : UnitInterval→ℝ) (hg : Measurable g) :
    (∫ u:Input,u.2.val*g u.1 ∂(highWeightedPoisson d P).toMeasure)=
      Real.exp (d*(highWMoment P 0-1))*
        (∫ x,g x ∂(highProductPoisson (d*highWMoment P 0) (highTiltScalar P hP)).toMeasure) := by
  let Q := highWeightedPoisson d P
  have hQ : 0<highWMoment Q 0 := by
    unfold Q
    rw [highWeighted_poissonMoment hd]
    exact Real.exp_pos _
  have H := highTilt_test Q hQ hg
  rw [highTilt_poisson hd P hP hQ] at H
  have hp := (eq_div_iff hQ.ne').1 H
  unfold Q at hp
  rw [highWeighted_poissonMoment hd] at hp
  linarith only [mul_comm (∫ x,g x ∂(highProductPoisson (d*highWMoment P 0) (highTiltScalar P hP)).toMeasure)
    (Real.exp (d*(highWMoment P 0-1))),hp]

/-- The shared-blue containment and exact intensity split give the
common part and the remaining nonnegative overlap gain from one common
probability space. No stationarity premise is needed for this local inequality. -/
theorem highBlue_commonRead (j : ℕ) (P : ChannelLaw) {d : ℝ} (hd : 0≤d)
    (hP : 0<highWMoment P 0)
    (h₁ : 0<highWMoment (highRetainedMark j P) 0)
    (h₂ : 0<highWMoment (highBlueMark j P) 0)
    (g : UnitInterval→ℝ) (hg : Measurable g) (hG : ∀ u,0≤g u) (hDecr : Antitone g)
    {C : ℝ} (hC : ∀ u,‖g u‖≤C) :
    let mass := Real.exp (d*(highWMoment P 0-1))
    let ρ := d*highWMoment (highBlueMark j P) 0
    let full := highProductPoisson (d*highWMoment P 0) (highTiltScalar P hP)
    let retained := highProductPoisson (d*highWMoment (highRetainedMark j P) 0) (highTiltScalar _ h₁)
    let target := ∫ u:Input,u.2.val*(1-u.2.val)^j*g u.1 ∂(highWeightedPoisson d P).toMeasure
    (∫ u,g u ∂retained.toMeasure)≤(∫ u,g u ∂full.toMeasure) ∧
      (1-Real.exp (-ρ))*(∫ u:Input,u.2.val*g u.1 ∂(highWeightedPoisson d P).toMeasure)+
        mass*Real.exp (-ρ)*((∫ u,g u ∂full.toMeasure)-(∫ u,g u ∂retained.toMeasure))≤target := by
  dsimp only
  constructor
  · rw [highBlue_poisson_split j P hd hP h₁ h₂]
    exact highPoisson_decreasing_test _ _ g hg hDecr hC
  · have H := highBlue_actualDifference j P d g hg hG hC
    dsimp only at H
    rw [highBlue_weightedRead P hd hP g hg,highBlue_weightedRead (highRetainedMark j P) hd h₁ g hg] at H
    rw [highBlue_weightedRead P hd hP g hg]
    have hM : Real.exp (d*(highWMoment P 0-1))*Real.exp (-(d*highWMoment (highBlueMark j P) 0))=
        Real.exp (d*(highWMoment (highRetainedMark j P) 0-1)) := by
      rw [← Real.exp_add,highBlue_mark_moment_split j P 0]
      congr 1
      ring
    rw [← hM] at H
    linarith only [H]

end Response.SATSign
