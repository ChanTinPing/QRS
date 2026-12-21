module

public import SATEnergyPortRate
public import SATEnergyPortCompare
@[expose] public section

/-! Joint convergence of each finite public family. The required comparison
is deterministic and only required eventually for a fixed finite head. -/
noncomputable section
open scoped Classical ENNReal NNReal Topology BoundedContinuousFunction
open Filter Finset MeasureTheory Response.ER Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open ReverseReport ReverseReport.PortHead CensusReturn
set_option maxHeartbeats 400000
set_option maxRecDepth 5000

variable {d : ℕ} {e : LiteralEdgeReport d ↪ ℕ}
variable {F : Filter (Witness e)} {Γ : SignedReports d}

def framePart (x : Witness e) (s : Bool) (z : PortHead.Name)
    (g : ReadTest d) (T : Finset (Live d s z)) : ℝ :=
  charge (fun w : ↥T => fun k : OtherSlots z.2 => w.val.val k.val)
    (fun w => w.val.val z.2) (fun w => x.toSize.rate s z w.val) g (fun _ => x.reports (!s))

def frameBudget (x : Witness e) (s : Bool) (g : ReadTest d) : ℝ :=
  3 * ((MacroN d e x.toSize.m x.toSize.N : ℝ) / x.toSize.N) *
    ∫ q,g q ∂(x.reports s : Measure _)

theorem framePart_limit (hk : Tendsto Witness.key F threeCutoff)
    (hr : Tendsto Witness.reports F (𝓝 Γ)) (hp : BayesProof.Prior Γ)
    (s : Bool) (z : PortHead.Name) (g : ReadTest d) (T : Finset (Live d s z)) :
    Tendsto (fun x : Witness e => framePart x s z g T) F (𝓝 (part s z Γ g T)) := by
  refine PortHead.limit F (fun w : ↥T => fun k : OtherSlots z.2 => w.val.val k.val)
    (fun w => w.val.val z.2) g (fun x w => x.toSize.rate s z w.val) (fun w => coef s z w.val)
    (fun w => rate_lim hk hp s z w.val) ?_ (Eventually.of_forall fun x w => x.toSize.rate_nn s z w.val)
    (fun x _ => x.reports (!s)) (fun _ => Γ (!s)) (fun _ => tendsto_pi_nhds.mp hr (!s))
  exact fun _ => div_nonneg ENNReal.toReal_nonneg (prod_nonneg fun _ _ => ENNReal.toReal_nonneg)

theorem budget_limit (hk : Tendsto Witness.key F threeCutoff)
    (hr : Tendsto Witness.reports F (𝓝 Γ)) (s : Bool) (g : ReadTest d) :
    Tendsto (fun x : Witness e => frameBudget x s g) F (𝓝 (testBound Γ s g)) :=
  (((macro_filter e).comp hk).const_mul 3).mul
    ((ProbabilityMeasure.continuous_integral_of_compactSpace g.toContinuousMap).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mp hr s))

def FiniteRead (F : Filter (Witness e)) : Prop :=
  ∀ s, ∀ g : ReadTest d, Lifted g → (∀ x, 0 ≤ g x) →
    ∀ U : Finset PortHead.Name, ∀ T : ∀ z : PortHead.Name, Finset (Live d s z),
      ∀ᶠ x in F, (∑ z ∈ U,framePart x s z g (T z)) ≤ frameBudget x s g

theorem bayes_from_finite [NeBot F] (hk : Tendsto Witness.key F threeCutoff)
    (hr : Tendsto Witness.reports F (𝓝 Γ)) (hv : FiniteRead F) :
    CountableBayes d Γ := by
  have hp : BayesProof.Prior Γ := price_bary hk hr
  apply countable_of_valid hp
  intro s g hg hn U T
  exact le_of_tendsto_of_tendsto
    (tendsto_finsetSum U fun z _ => framePart_limit hk hr hp s z g (T z))
    (budget_limit hk hr s g) (hv s g hg hn U T)

#print axioms bayes_from_finite
end Response.SATModel.EnergyBridge.WindowTrace
