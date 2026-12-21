module

public import ERResidualBranch
@[expose] public section

/-! The socket set is fixed before the limit. Each physical branch
may be bounded separately at an arbitrary fixed type and position. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
open Response.ER.Pins

variable {l k : ℕ} {d : ℝ} {hd : 0 < d} {π : Stars l A k} {rev : A → A}
namespace Trial
variable (z : Trial hd π rev) (a : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ)

def AtPosition (t : FactoryPort l) (ε : ℝ) : Prop :=
  letI := z.row.letters
  letI := z.row.coordinates
  letI := reserve_ne l z.size
  letI : NeZero (depths z.size) := ⟨(depth_bounds l z.size).1.ne'⟩
  let b := z.row.shorter (suffix_size z.lower)
  ∀ s, 0 < (actualNominationLaw b.trial socketAt).w (s,t) →
    |branchGap b (depths z.size) a g s t| ≤ ε

theorem rooted_old {ε : ℝ} (h : ∀ t, z.AtPosition a g t ε) :
    |z.leftRead a g - z.rootedRead a g| ≤ ε := by
  let := z.row.letters
  let := z.row.coordinates
  let := reserve_ne l z.size
  let : NeZero (depths z.size) := ⟨(depth_bounds l z.size).1.ne'⟩
  exact branches_suffice (z.row.shorter (suffix_size z.lower)) (depths z.size) a g
    (fun s t => h t s)

end Trial

def ComparePositions (hd : 0 < d) (π : Stars l A k) (rev : A → A) :=
  ∀ (a : A →₀ ℕ) (g : (Channel A) →ᵇ ℝ) (t : FactoryPort l) (ε : ℝ), 0 < ε →
    ∀ᶠ i in atTop, ∀ z : Trial hd π rev, z.size = i → z.AtPosition a g t ε

theorem pairs_of_positions {p₀ : ℝ} (hp : 0 < p₀) (hp₀ : ∀ c, p₀ ≤ (marginal hd π).w c)
    (cmp : ComparePositions hd π rev) : ComparePairs hd π rev := by
  intro a g u hz
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have step := Filter.eventually_all.mpr fun t => cmp a g t _ (half_pos he)
  have back := Trial.rooted_limit a g hp hp₀ u hz
  filter_upwards [hz.eventually step,Metric.tendsto_nhds.mp back _ (half_pos he)] with i h k
  rw [Real.dist_eq,sub_zero] at k ⊢
  refine (abs_sub_le _ ((u i).rootedRead a g) _).trans_lt ?_
  exact (add_lt_add_of_le_of_lt (Trial.rooted_old _ _ _ (fun t => h t _ rfl)) k).trans_eq
    (add_halves ε)

#print axioms pairs_of_positions
end Response.ERLower.Macro
