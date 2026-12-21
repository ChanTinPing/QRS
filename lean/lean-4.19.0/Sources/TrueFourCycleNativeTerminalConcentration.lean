module

public import TrueFourCycleNativeTerminalVarianceAssembly
public import TrueFourCycleNativeTerminalHighSum
@[expose] public section

/-! Full noisy-suffix bound on the genuine accepted-prefix law.
All auxiliary path prices have been discharged; only the stated
actual prefix geometry defines which prefixes are kept. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival.Timeline Filter
open scoped BigOperators Topology
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

theorem eventually_annealed_native_C4_variance {u a : ℝ} (hu : 0<u) (ha : 0<a)
    (haThin : a≤2*sharedCutEta) (δ : ℕ→ℝ)
    (hδ : ∀ᶠ n : ℕ in atTop,0≤δ n ∧ δ n≤(n:ℝ)^(-u)) :
    ∀ᶠ n : ℕ in atTop,∀ (T : Finset Offer) (g : Graph) (good : ℕ→Graph→Prop),
    let H := lowerCommonSteps n
    let Q := prefixLaw T H g
    ∀ (keep : PrefixTrace H→Prop) (p : ℝ),
      0≤p → p≤(n:ℝ)^(-99/200:ℝ) →
      (∀ h,keep h → traceGood good 0 g h ∧
        NativeTerminalEndpoint n a T (host g h) ∧ NativeTerminalC4Geometry n (host g h)) →
      InducedSpreadTracker T good (nativeTerminalWidth n) H n (lowerCommonM₀ n) (δ n) (lowerCommonEll n) →
      Canonical g → T.card≤n^3 → g.toFinset.card≤n^2 →
      (∑ h∈Q.outcomes,Q.weight h*(if keep h then nativeTerminalC4Variance n T (host g h) p else 0))≤
        (n:ℝ)^(299/100:ℝ) := by
  filter_upwards [eventually_native_terminal_high_sum hu ha haThin δ hδ,
    eventually_annealed_native_C4_variance_from_high_control ha haThin] with n hHigh hAs
  intro T g good H Q keep p hp hp' hKeep hTrack hCanon hOffers hEdges
  exact hAs T g keep p hp hp' (fun h hw => (hKeep h hw).2)
    (hHigh T g good keep (fun h hw => ⟨(hKeep h hw).1,(hKeep h hw).2.1⟩)
      hTrack hCanon hOffers hEdges)

end
end JSP960.TrueFourCycle

