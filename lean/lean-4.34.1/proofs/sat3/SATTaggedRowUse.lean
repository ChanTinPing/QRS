module

public import SATTaggedResidual
@[expose] public section

/-! Extract the positive and adjacent residual inequalities needed
at every surviving row coordinate. -/
noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory Set
open Response.SAT
open Response.ER (UnitInterval Law)

def raw (d : ℝ) (P : ChannelLaw) (j t : ℕ) :=
  ∫ x, x.2.val*(1-x.2.val)^j*(1-x.1.val)^t ∂(highWeightedPoisson d P).toMeasure

def resid (d : ℝ) (P : ChannelLaw) (j t : ℕ) :=
  raw d P j t - taggedP d P j * raw d P 0 t

def observable (t : ℕ) (x : UnitInterval) := (1-x.val)^t

theorem obs_cont (t : ℕ) : Continuous (observable t) := by unfold observable; fun_prop

theorem obs_anti (t : ℕ) : Antitone (observable t) := by
  intro x y h
  exact pow_le_pow_left₀ (sub_nonneg.2 y.property.2)
    (sub_le_sub_left (show x.val ≤ y.val from h) 1) t

theorem obs_ref {d : ℝ} (hd : 0 ≤ d) (P : ChannelLaw) (hP : 0 < highWMoment P 0) (t : ℕ) :
    raw d P 0 t = normal d P *
      ∫ x, observable t x ∂(highProductPoisson (d*highWMoment P 0) (highTiltScalar _ hP)).toMeasure := by
  simpa only [raw,pow_zero,mul_one,normal,observable] using
    highBlue_weightedRead P hd hP (observable t) (obs_cont t).measurable

theorem resid_nonneg {d : ℝ} (hd : 0 ≤ d) (P : ChannelLaw)
    (hP : 0 < highWMoment P 0) (j t : ℕ) : 0 ≤ resid d P j t := by
  have h := associated P hP hd (F:=fun x => x^j) (by fun_prop)
    (fun {u v} hv hl _ => pow_le_pow_left₀ hv hl j) (obs_cont t) (obs_anti t)
  change (∫ x, x.2.val * (1-x.2.val)^j ∂(highWeightedPoisson d P).toMeasure) *
    (∫ x, observable t x ∂(highProductPoisson (d*highWMoment P 0) (highTiltScalar _ hP)).toMeasure)
    ≤ raw d P j t at h
  unfold resid
  rw [tag_mass hd P j,mul_assoc,← obs_ref hd P hP t] at h
  exact sub_nonneg.2 h

theorem resid_step {d : ℝ} (hd : 0 ≤ d) (P : ChannelLaw)
    (hP : 0 < highWMoment P 0) (j t : ℕ) :
    (j:ℝ)*resid d P (j+1) t ≤ ((j:ℝ)+1)*resid d P j t := by
  let W := (highWeightedPoisson d P).toMeasure
  have H (f : UnitInterval → ℝ) (hf : Continuous f) :
      (∫ x, weighted (stepDiff j) x.2 * f x.1 ∂W) =
        ((j:ℝ)+1) * (∫ x, x.2.val*(1-x.2.val)^j*f x.1 ∂W) -
        (j:ℝ) * (∫ x, x.2.val*(1-x.2.val)^(j+1)*f x.1 ∂W) := by
    rw [← integral_const_mul,← integral_const_mul,← integral_sub (compact_int (by fun_prop))
      (compact_int (by fun_prop))]
    apply integral_congr_ae
    filter_upwards [] with x
    unfold weighted stepDiff
    ring
  have h := associated P hP hd (F:=stepDiff j) (by unfold stepDiff; fun_prop)
    (fun {u v} hv hl hu => stepDiff_mono hv hl hu j) (obs_cont t) (obs_anti t)
  have h₀ := H (fun _ => (1:ℝ)) continuous_const
  simp only [mul_one,W,tag_mass hd P] at h₀
  unfold paint at h
  rw [h₀,H _ (obs_cont t)] at h
  have he := obs_ref hd P hP t
  unfold resid
  rw [he]
  unfold raw
  unfold observable W at *
  linarith only [h]

#print axioms resid_step
end Response.SATSign.Tagged
