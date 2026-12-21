module

public import Response.SAT.GFactor
@[expose] public section
open MeasureTheory Finset Filter
open scoped Topology
noncomputable section
namespace Response.SAT.Green
open Reflection Observation Disk.Geo
variable {A M N : ChannelLaw} {ρ σ : ER.Law}

def squares (ρ : ER.Law) (N : ChannelLaw) (j : ℕ) :=
  ∑ s ∈ Finset.range j, coeff s * ∑ n ∈ Finset.range j, act ρ (vector N s) n ^ 2

theorem square_limit (d : ℝ) (ha : Calibrated ρ A) (hm : Calibrated σ M)
    (hn : Calibrated σ N) (hr : safe ρ) (hs : safe σ)
    (hb : ∀ᵐ p ∂M.toMeasure, End.bit p.2.val)
    (hu : ∀ᵐ p ∂A.toMeasure, End.bit p.2.val) :
    Tendsto (fun j => 2*d^2*squares ρ N j) atTop (𝓝 (secondMark d M N A)) := by
  let μ := draw (coupled A A) N N
  have ha₁ : ∀ᵐ z ∂μ, End.bit z.1.1.2.val :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hu)
  have ha₂ : ∀ᵐ z ∂μ, End.bit z.1.2.2.val :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae hu)
  have hp : ∀ᵐ z ∂μ, 0 < z.1.1.1.val :=
    Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae (ha.safe hr).1)
  have hq : ∀ᵐ z ∂μ, 0 < z.2.2.1.val :=
    Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_snd.ae (hn.safe hs).1)
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun j => cut j z) atTop (𝓝 (load true z)) := by
    filter_upwards [ha₁,ha₂,hp,hq] with z h₁ h₂ h₃ h₄
    exact cut_limit h₁ h₂ h₃ h₄
  have hh (j : ℕ) : ∀ᵐ z ∂μ, ‖cut j z‖ ≤ load true z := by
    filter_upwards [hlim] with z hz
    rw [Real.norm_of_nonneg (cut_nn _ _)]
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hz
      ((eventually_ge_atTop j).mono (fun _ hj => cut_mono z hj))
  have hi := tendsto_integral_of_dominated_convergence (load true)
    (fun j => (cut_int A N j).aestronglyMeasurable) (signal true ha hm hn hr hs hb).1 hh hlim
  have hz : (∫ z, load false z ∂μ) = 0 := by
    have he : load false =ᵐ[μ] (fun _ => 0) := ha₂.mono fun z h => same_zero z h
    rw [integral_congr_ae he]; simp
  rw [joint d ha hm hn hr hs hb,hz,add_zero]
  simp only [cut_eq ha] at hi
  exact hi.const_mul _

end Response.SAT.Green
#print axioms Response.SAT.Green.square_limit
