module

public import ERResidualOffer
public import ERResidualReduction
@[expose] public section

/-! The only physical comparison needed is between two finite
averages on the same row and pin observation. The late-row
quantifier can be checked on arbitrary sequences of real trials. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
section

variable {Z₀ Y S : Type} [Fintype Z₀] [Fintype Y] [Fintype S] [Nonempty S]
    [Nonempty A] {rev : A → A} {m h H T : ℕ} [NeZero H] [NeZero T]
    {U L : Type} [Fintype U] [Fintype L] (b : SingleStage rev Z₀ Y S m h H)
    (u : Probe.Law U) (star : U → Fin h → A) (layout : L × Bool ≃ Fin h)


variable {k l : ℕ} {d : ℝ} (hd : 0 < d) (π : Stars l A k)

def oldRead (T : ℕ) [NeZero T] (j : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ) :=
  avg (obsLaw b u star layout T) (fun o =>
    holeValue b u star layout j o * g (channelAt b u star layout o))

def newRead (T : ℕ) [NeZero T] (j : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ) :=
  avg (obsLaw b u star layout T) (fun o =>
    avg (socketLaw hd l) fun t => requestValue b u star layout hd π j o t *
      g (channelAt b u star layout o))
end

variable {d : ℝ} {k l : ℕ}
    {hd : 0 < d} {π : Stars l A k} {rev : A → A}

namespace Trial
variable (z : Trial hd π rev) (j : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ)

def leftRead : ℝ :=
  letI := z.row.letters
  letI := z.row.coordinates
  letI := reserve_ne l z.size
  letI : NeZero (depths z.size) := ⟨(depth_bounds l z.size).1.ne'⟩
  oldRead (z.row.shorter (suffix_size z.lower)).trial (tapes π 0) starTags (portLayout l)
    (depths z.size) j g

def rightRead : ℝ :=
  letI := z.row.letters
  letI := z.row.coordinates
  letI := reserve_ne l z.size
  letI : NeZero (depths z.size) := ⟨(depth_bounds l z.size).1.ne'⟩
  newRead (z.row.shorter (suffix_size z.lower)).trial (tapes π 0) starTags (portLayout l)
    hd π (depths z.size) j g

theorem gap_read : z.read (fun Γ =>
    residual (socketWeight hd) (macroRaw hd π rev) (clippedMonomial j) Γ * g Γ) =
    z.leftRead j g - z.rightRead j g := by
  let := z.row.letters
  let := z.row.coordinates
  let := reserve_ne l z.size
  let : NeZero (depths z.size) := ⟨(depth_bounds l z.size).1.ne'⟩
  exact residual_offers (T := depths z.size) (z.row.shorter (suffix_size z.lower)).trial
    (tapes π 0) starTags (portLayout l) hd π j g

end Trial

def ComparePairs (hd : 0 < d) (π : Stars l A k) (rev : A → A) :=
  ∀ (j : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ) (z : ℕ → Trial hd π rev),
    Tendsto (fun n => (z n).size) atTop atTop →
    Tendsto (fun n => (z n).leftRead j g - (z n).rightRead j g) atTop (𝓝 0)

theorem finite_of_pairs (h : ComparePairs hd π rev) : FiniteResidual hd π rev := by
  intro j g
  simp_rw [Trial.gap_read]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  by_contra fail
  have f (n : ℕ) : ∃ z : Trial hd π rev, n ≤ z.size ∧ ε ≤ dist (z.leftRead j g - z.rightRead j g) 0 := by
    by_contra! hn
    apply fail
    filter_upwards [Trial.size_lim.eventually (eventually_ge_atTop n)] with z hz
    exact hn z hz
  choose z hz hbad using f
  have lim := h j g z (tendsto_atTop_mono hz tendsto_id)
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp lim _ he).exists
  exact (hbad n).not_gt hn

end Response.ERLower.Macro

namespace Response.ERLower.WordKernel
open Filter Response.ER Macro

theorem consequences_of_pairs
    (cmp : ∀ᶠ k : ℕ in atTop, ∀ (d : ℝ) (w : Mixed.Scale k d), 0 < score k d →
      ∀ D, ∀ᶠ l in atTop, ComparePairs w.pos (population w.pos w.hk D l) (reversal w.pos w.hk D l)) :
    largeColourThreshold ∧ (∀ᶠ k : ℕ in atTop,fixedSides k) ∧
      (∀ᶠ d : ℝ in atTop, ∃ k,location d k) := by
  apply consequences_of_residual
  filter_upwards [cmp] with k h
  intro d w hs D
  filter_upwards [h d w hs D] with l p
  exact residual_of_finite (Stock.positive w.pos _) (finite_of_pairs p)

#print axioms consequences_of_pairs
end Response.ERLower.WordKernel
