module

public import Response.SATModel.Boundary
public import Response.SATGraph.FactoryDiagonal
public import Response.SAT.Faces
@[expose] public section

/-!
# The two outstanding lower-side interfaces, with separate error terms

The stationary tests and the planted finite graph use precisely the same
prior and rate. No claim is made here about either of the two hypotheses.
The graph input can have a positive slack, and the channel bound can have
a different positive slack. Neither a limiting graph formula nor existence
of a maximizer is assumed.
-/
noncomputable section
namespace Response.SATModel.Boundary
open MeasureTheory Real Filter Topology
open SATGraph (PaperFactory minDensity)
open SAT (ChannelLaw Calibrated)

/-- For each positive tolerance and finite set of degree profiles the same
finite factory has to control the repair cost, the profile error and the cost
of **all** fixed channels. Only the last is subject to the score premise. -/
def Realization (slack : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ T : Finset SATGraph.Shape,
    ∃ F : PaperFactory density,
      (∀ᶠ t in atTop, F.repairs t ≤ ε) ∧
      (∀ a ∈ T, 0 < SATGraph.degree a → ∀ᶠ t in atTop, F.short t a ≤ ε) ∧
      ∀ b : ℝ, 0 < b →
        (∀ μ : ChannelLaw, Calibrated prior μ → SAT.score rate μ < b) →
        F.sampler.FixedBound ((b+slack+ε)*F.u/density)

def StationaryBill (ε : ℝ) : Prop :=
  ∀ μ : ChannelLaw, Calibrated prior μ → μ = SAT.transform rate μ → SAT.score rate μ ≤ ε

theorem gain {ε : ℝ} (h : StationaryBill ε) (μ : ChannelLaw)
    (hm : Calibrated prior μ) : SAT.score rate μ ≤ ε :=
  SAT.stationary_bound rate_pos regular stationary second_pos h hm

theorem available {ε δ : ℝ} (he : 0 ≤ ε) (hs : StationaryBill ε)
    (hg : Realization δ) : PaperFactory.Available density (ε+δ) := by
  intro t ht T
  obtain ⟨F,hf,hp,hb⟩ := hg (t/2) (by positivity) T
  have h := hb (ε+t/2) (by positivity)
    (fun μ hm => lt_of_le_of_lt (gain hs μ hm) (by linarith))
  rw [show ε+t/2+δ+t/2 = ε+δ+t by ring] at h
  exact ⟨F, hf.mono fun _ hh => hh.trans (by linarith),
    fun a ha hn => (hp a ha hn).mono fun _ hh => hh.trans (by linarith), h⟩

theorem residual {ε δ : ℝ} (he : 0 ≤ ε) (hd : 0 ≤ δ) (hs : StationaryBill ε)
    (hg : Realization δ) : minDensity density ≤ √(density*(ε+δ)/2) :=
  PaperFactory.Available.bound density_pos (add_nonneg he hd) (available he hs hg)

theorem null_energy {κ : ChannelLaw → ℝ}
    (hs : SAT.Faces prior rate κ) (hg : Realization 0) :
    Tendsto (fun n => energy n density) atTop (𝓝 0) := by
  have hz : StationaryBill 0 := fun μ hm _ =>
    SAT.no_gain_of_faces rate_pos regular stationary second_pos hs μ hm
  exact PaperFactory.Available.zero density_pos (by simpa using available le_rfl hz hg)

theorem strict_threshold {κ : ChannelLaw → ℝ}
    (hs : SAT.Faces prior rate κ) (hg : Realization 0)
    {a : ℝ} {m : ℕ → ℕ} (ha : 0 ≤ a)
    (hm : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 a)) :
    (a < density → Tendsto (fun n => fixedSat n (m n)) atTop (𝓝 1) ∧
      ∀ u, Tendsto (fun n => properSat u n (m n)) atTop (𝓝 1)) ∧
    (density < a → Tendsto (fun n => fixedSat n (m n)) atTop (𝓝 0) ∧
      ∀ u, Tendsto (fun n => properSat u n (m n)) atTop (𝓝 0)) :=
  strict_sides chosen density_lt (null_energy hs hg) ha hm

#print axioms gain
#print axioms available
#print axioms residual
#print axioms null_energy
#print axioms strict_threshold
end Response.SATModel.Boundary
