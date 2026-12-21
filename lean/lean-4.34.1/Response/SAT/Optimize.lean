module

public import Response.SAT.Slot
public import Response.SAT.Join
public import Response.SAT.Cont
public import Response.SAT.Cubic
@[expose] public section
open MeasureTheory Real
noncomputable section
namespace Response.SAT
open ER (Law)

variable {ρ : Law} {μ ν : ChannelLaw} {d : ℝ}

theorem inserted_edge (hr : Regular ρ) (hs : scalar d ρ = ρ)
    (hm : Calibrated ρ μ) (hn : Calibrated ρ ν) :
    fee (armPair d μ) (added d μ ν) - fee (armPair d μ) (added d μ μ) =
    edge (transform d μ) μ ν - edge (transform d μ) μ μ := by
  have ht := (admissible hr hs hm).interior hr
  have hi := hm.interior hr
  obtain ⟨ha,ha'⟩ := average_append hr hm hn d
  obtain ⟨hb,hb'⟩ := average_append hr hm hm d
  obtain ⟨hc,hc'⟩ := slot_edge ht hi ν
  obtain ⟨he,he'⟩ := slot_edge ht hi μ
  rw [ha',hb',← hc',← he',← integral_sub ha hb,← integral_sub hc he,
    transform_mean hm (hr.positive d) (show Measurable (fun p => slot μ ν p - slot μ μ p)
      from (slot_meas μ ν).sub (slot_meas μ μ))]
  apply integral_congr_ae
  have hx : ∀ᵐ p ∂stars d μ, 0 < p.1.1.val :=
    Measure.quasiMeasurePreserving_fst.ae ((hm.arm d).safe (hr.safe_arm d)).1
  exact hx.mono (signed_append hm hn)

theorem derivative (hd : 0 ≤ d) (hr : Regular ρ) (hs : scalar d ρ = ρ)
    (hm : Calibrated ρ μ) :
    HasDerivWithinAt (score d ∘ along μ (transform d μ))
      (4*d*gap μ (transform d μ)) (Set.Ioi 0) 0 := by
  have ht := admissible hr hs hm
  have hx := (site_right hd hr hm ht).sub ((edge_right hr hm ht).const_mul (4*d/3))
  rw [inserted_edge hr hs hm ht,edge_cycle (transform d μ) μ (transform d μ),
    edge_cycle (transform d μ) (transform d μ) μ,edge_cycle (transform d μ) μ μ] at hx
  convert hx using 1
  · rfl
  unfold gap
  ring

theorem stationary_maximum (hd : 0 < d) (hr : Regular ρ) (hs : scalar d ρ = ρ)
    (hp : 0 < ∫ x, x.val * x.val ∂ρ.toMeasure)
    (hm : Calibrated ρ μ) (hmax : IsMaxOn (score d) {ν | Calibrated ρ ν} μ) :
    μ = transform d μ := by
  have ht := admissible hr hs hm
  apply star_fixed hm ht (hm.interior hr) (ht.interior hr) hp hd (derivative hd.le hr hs hm)
  intro t _ _
  simp only [Function.comp_apply,along_zero]
  exact hmax (hm.along ht t)

theorem no_gain_of_regions (hd : 0 < d) (hr : Regular ρ) (hs : scalar d ρ = ρ)
    (hp : 0 < ∫ x, x.val * x.val ∂ρ.toMeasure)
    {price : ChannelLaw → ℝ} (checks : Regions ρ (transform d) (score d) price)
    (μ : ChannelLaw) (hm : Calibrated ρ μ) :
    score d μ ≤ 0 := by
  refine no_gain_of_edge hp hr hd (score_cont hd.le hr hm)
    (fun _ h => admissible hr hs h) ?_ checks μ hm
  intro ν hn
  exact ⟨along ν (transform d ν),along_zero _ _,fun t _ _ => hn.along (admissible hr hs hn) t,
    derivative hd.le hr hs hn⟩

end Response.SAT
#print axioms Response.SAT.stationary_maximum
#print axioms Response.SAT.no_gain_of_regions
