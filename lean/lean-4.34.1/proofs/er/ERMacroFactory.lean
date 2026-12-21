module

public import ERMacroScale
public import ERFactorySpare
public import ERMacroMean
@[expose] public section

/-! A concrete source factory for the raw-repair transfer. The number
of macro slots, degree laws, and failure probability are all derived. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Real Response.ER Response.ER.Profile Response.ER.Probe Response.Regular
open scoped Classical Topology

variable {d : ℝ} {k : ℕ} {R H : ℕ → ℕ}

abbrev Draw (d : ℝ) (K : ℕ → ℕ) (i : ℕ) := I d (K i) i → Z (K i)

def word (d : ℝ) (K : ℕ → ℕ) (i : ℕ) (z : Draw d K i) :
    PairWord (Fin (host i)) (M d (K i) i) :=
  assembled (fun j => blocks d (K j) j) (fun j => slots d (K j) j) i z

theorem scale (hd : 0 < d) (K : ℕ → ℕ)
    (hB : Tendsto (fun i => (B (K i):ℝ)/host i) atTop (𝓝 0)) :
    Tendsto (fun i => √((Fintype.card (I d (K i) i) : ℝ) *
      (Fintype.card (W (K i)) : ℝ)^2 / 2) / host i) atTop (𝓝 0) := by
  simp only [I,W,Fintype.card_fin]
  exact macro_scale (a:=fun i => N d (K i) i) (b:=fun i => B (K i)) (density hd K hB) hB

theorem packed_limit (hd : 0 < d) (K : ℕ → ℕ)
    (hB : Tendsto (fun i => (B (K i):ℝ)/host i) atTop (𝓝 0))
    (hK : Tendsto K atTop atTop) :
    Tendsto (fun i => avg (tensor (q hd (K i) i))
      (factoryBad (blocks d (K i) i) (word d K i))) atTop (𝓝 0) :=
  factory_failure_zero (fun i => q hd (K i) i) (fun i => blocks d (K i) i)
    (fun i => slots d (K i) i) hd (density hd K hB) (mean hd K hB hK) (scale hd K hB)

theorem shortfall (hd : 0 < d) (a : ℕ) (ha : 0 < a) :
    let K := cutoff B
    Tendsto (fun i => avg (tensor (q hd (K i) i)) (fun z =>
      degreeShort (poissonMass d) (word d K i z) a)) atTop (𝓝 0) := by
  intro K
  exact source_shortfall_zero (fun i => q hd (K i) i) (fun i => blocks d (K i) i) (word d K)
    (fun i => NeZero.pos (host i)) ha (by unfold poissonMass; positivity)
    (mean hd K (cutoff_small B) (cutoff_top B) a ha) (scale hd K (cutoff_small B))
    (packed_limit hd K (cutoff_small B) (cutoff_top B))

theorem raw (hd : 0 < d) (K : ℕ → ℕ)
    (hB : Tendsto (fun i => (B (K i):ℝ)/host i) atTop (𝓝 0))
    (hK : Tendsto K atTop atTop)
    (Q : ∀ i, Draw d K i → Probe.Law (ObservedPairs (M d (K i) i) (H i)))
    (hCost : Tendsto (fun i => avg (tensor (q hd (K i) i)) (fun z =>
      Response.SATGraph.flatCost (Q i z)) / (host i:ℝ)) atTop (𝓝 0))
    (hBudget : Tendsto (fun i => ((R i:ℝ)+H i)/(host i:ℝ)) atTop (𝓝 0))
    (hColour : ∀ᶠ i : ℕ in atTop, 3/4 ≤ avg (tensor (q hd (K i) i)) (fun z =>
      avg (Q i z) (oldPairPossible k (R i) (word d K i z)))) :
    RawRepair k d :=
  raw_of_assembled (fun i => q hd (K i) i) (fun i => blocks d (K i) i)
    (fun i => slots d (K i) i) hd (density hd K hB) (mean hd K hB hK) (scale hd K hB)
    Q hCost hBudget hColour

#print axioms shortfall
#print axioms raw
end Response.ERLower.Macro
