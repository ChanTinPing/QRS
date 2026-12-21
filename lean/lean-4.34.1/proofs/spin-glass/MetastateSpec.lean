module

public import GibbsLimits
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.Disintegration.Unique
@[expose] public section

namespace FVGibbs.Metastate
open MeasureTheory ProbabilityTheory Filter FVExterior BoundaryGap TopologicalSpace
open InfiniteExterior (Ω)
open scoped Topology ENNReal
noncomputable section

def resample (F : Finset Key) (ω s : Ω) : Ω := fun e => if e ∈ F then s e else ω e

def Asym : Set State := {p | reverse p ≠ p}

structure Act (β σ : ℝ) (j : Selection) (T : Finset Key → Ω → Ω → State → State) : Prop where
  cont : ∀ F, Continuous (fun z : (Ω × State) × Ω => T F z.1.1 z.2 z.1.2)
  law : ∀ F, ∀ᶠ n in atTop, ∀ ω s, T F ω s (plus β σ j n ω) = plus β σ j n (resample F ω s)
  asym : ∀ F ω s p, T F ω s p ∈ Asym ↔ p ∈ Asym

end
end FVGibbs.Metastate
