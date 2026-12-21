module

public import ERResidualPhysicalBranch
@[expose] public section

/-! It suffices to exhibit the physical comparison for one supported type at a time. -/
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

open Response.SATGraph.Pairing
variable [Nonempty A] {l k : ℕ} {d : ℝ}


variable {hd : 0 < d} {π : Stars l A k} {rev : A → A}

set_option maxHeartbeats 950000 in
theorem positions_of_physical {p₀ : ℝ} (hp : 0 < p₀) (hp₀ : ∀ a, p₀ ≤ (marginal hd π).w a)
    (cmp : PhysicalComparison hd π rev) : ComparePositions hd π rev := by
  intro a g τ ε he
  obtain ⟨δ,hδ,step⟩ := cut_transfer hd π rev a g τ hp hp₀ he
  filter_upwards [step,cmp τ δ hδ,actual_late_typed_geometry l τ.1.val hp] with i tr close geom
  intro z hi
  subst i
  let _ := z.row.coordinates
  let _ := reserve_ne l z.size
  let _ : NeZero (depths z.size) := ⟨(depth_bounds l z.size).1.ne'⟩
  have floor := (start_bounds (h:=earlyPairs l z.size) (B_pos l)).1.trans
    (Nat.mul_le_mul_right _ z.lower)
  have lo : earlyPairs l z.size ≤ z.blocks*B l := by omega
  have len := (geom z.blocks τ.1.val lo le_rfl).2.2.1
  have bound (m : ℕ) (eq : m = firstCount l z.size z.blocks τ.1.val + τ.1.val)
      (b : Buffer hd π rev z.blocks m (hiddenPairs l z.size+B l) (radius z.size)) :
      ∀ r, 0 < (actualNominationLaw b.trial socketAt).w (r,τ) →
      |branchGap b (depths z.size) a g r τ| ≤ ε := by
    subst m
    intro r hr
    rw [branch_on_letters]
    exact tr z.blocks z.upper.le b.trial rfl b.sym le_rfl r _
      (close z.blocks z.upper.le lo b r hr)
  exact bound _ (by unfold firstCount; omega) (z.row.shorter (suffix_size z.lower))

#print axioms positions_of_physical
end Response.ERLower.Macro
