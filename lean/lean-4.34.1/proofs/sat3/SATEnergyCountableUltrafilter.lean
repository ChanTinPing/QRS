module

public import Mathlib.Order.Filter.Curry
public import Mathlib.Topology.Compactness.Compact
@[expose] public section

/-! A full contradictory family along nested cutoffs admits a single
cofinal ultrafilter along which both orientations converge jointly.
No interchange of the three cutoff orders is made. -/
open scoped Topology
open Filter
namespace Response.SATModel.ReverseReport

def threeCutoff : Filter (ℕ × ℕ × ℕ) :=
  (atTop : Filter ℕ).curry ((atTop : Filter ℕ).curry atTop)

theorem cofinal_compact {I X : Type*} [TopologicalSpace X] [CompactSpace X]
    (key : I → ℕ × ℕ × ℕ) (u : I → X)
    (h : ∃ᶠ m : ℕ in atTop, ∃ᶠ D : ℕ in atTop, ∃ᶠ N : ℕ in atTop,
      ∃ w, key w = (m,D,N)) :
    ∃ (F : Filter I) (_ : NeBot F) (x : X), Tendsto key F threeCutoff ∧ Tendsto u F (𝓝 x) := by
  have : NeBot (comap key threeCutoff) := by
    rw [comap_neBot_iff_frequently,threeCutoff,frequently_curry_iff]
    simp only [frequently_curry_iff]
    exact h
  let U := Ultrafilter.of (comap key threeCutoff)
  exact ⟨U, inferInstance, (U.map u).lim,
    tendsto_iff_comap.mpr (Ultrafilter.of_le _), (U.map u).le_nhds_lim⟩

#print axioms cofinal_compact
end Response.SATModel.ReverseReport
