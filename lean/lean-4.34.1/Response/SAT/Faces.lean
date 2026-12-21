module

public import Response.SAT.Optimize
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open ER (Law)

variable {ρ : Law} {μ : ChannelLaw} {d : ℝ}

theorem stationary_bound (hd : 0 < d) (hr : Regular ρ) (hs : scalar d ρ = ρ)
    (hp : 0 < ∫ x, x.val * x.val ∂ρ.toMeasure)
    {b : ℝ} (test : ∀ μ, Calibrated ρ μ → μ = transform d μ → score d μ ≤ b)
    (hm : Calibrated ρ μ) : score d μ ≤ b := by
  obtain ⟨ν,hn,hmax⟩ := (channel_compact ρ).exists_isMaxOn ⟨μ,hm⟩ (score_cont hd.le hr hm)
  exact (hmax hm).trans (test ν hn (stationary_maximum hd hr hs hp hn hmax))

structure Faces (ρ : Law) (d : ℝ) (price : ChannelLaw → ℝ) : Prop where
  box : ∀ μ, Calibrated ρ μ → μ = transform d μ → mixed μ 2 0 ≤ 0.383 → score d μ ≤ 0
  reveal : ∀ μ, Calibrated ρ μ → μ = transform d μ → 0.368 ≤ mixed μ 2 0 →
    price μ ≤ 0.74 → score d μ ≤ 0
  middle : ∀ μ, Calibrated ρ μ → μ = transform d μ → 0.383 ≤ mixed μ 2 0 →
    mixed μ 2 0 ≤ 0.393 → 0.74 ≤ price μ → score d μ ≤ 0
  high : ∀ μ, Calibrated ρ μ → μ = transform d μ → 0.393 ≤ mixed μ 2 0 →
    0.74 ≤ price μ → score d μ ≤ 0

theorem no_gain_of_faces (hd : 0 < d) (hr : Regular ρ) (hs : scalar d ρ = ρ)
    (hp : 0 < ∫ x, x.val * x.val ∂ρ.toMeasure)
    {price : ChannelLaw → ℝ} (checks : Faces ρ d price)
    (μ : ChannelLaw) (hm : Calibrated ρ μ) :
    score d μ ≤ 0 := by
  refine stationary_bound hd hr hs hp ?_ hm
  intro ν hn he
  rcases le_total (mixed ν 2 0) 0.383 with h|h
  · exact checks.box ν hn he h
  rcases le_total (price ν) 0.74 with k|k
  · exact checks.reveal ν hn he (by linarith) k
  rcases le_total (mixed ν 2 0) 0.393 with a|a
  · exact checks.middle ν hn he h a k
  exact checks.high ν hn he a k
end Response.SAT
#print axioms Response.SAT.no_gain_of_faces
