module

public import SATEnergyPairLimit
public import SATEnergyPortRate
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology
open Filter Finset MeasureTheory Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace
open ReverseReport ReverseReport.Pair CensusReturn
variable {d : ℕ} {e : LiteralEdgeReport d ↪ ℕ}
    {F : Filter (Witness e)} [NeBot F] {Γ : SignedReports d}
set_option maxHeartbeats 360000
set_option maxRecDepth 5000

theorem Size.unique_kept (x : Size e) (j : Letter d) (a b : x.F.A)
    (ha : x.letter a = some j) (hb : x.letter b = some j) : a=b := by
  let u : x.F.A → x.sample.colours := fun a => a
  have hu : Function.Injective u := fun _ _ h => h
  exact hu (Subtype.ext (((decode_eq e j (u a).val).mp ha).2.symm.trans
    ((decode_eq e j (u b).val).mp hb).2))

theorem pair_lsc (hk : Tendsto Witness.key F threeCutoff)
    (hr : Tendsto Witness.reports F (𝓝 Γ)) :
    ∀ η : ℝ, 0 < η → ∀ᶠ x in F,pairCharge Γ - η ≤ edgePrice x.toSize.F.sampler.p x.v := by
  intro η hη
  obtain ⟨s,hs,ha⟩ := good_head (price_bary hk hr) hη
  have he := head_limit (fun x : Witness e => x.toSize.mass) (mass_lim hk)
    (fun x j => x.toSize.mass_nn j) Witness.reports hr s hs (η/2)
  filter_upwards [he.eventually (lt_mem_nhds ha)] with x hx
  exact le_trans hx.le (finite_lower x.toSize.F.sampler.p x.v x.toSize.letter s
    x.bary x.toSize.F.sampler.hp (fun j _ => x.toSize.unique_kept j) (half_pos hη))

#print axioms pair_lsc
end Response.SATModel.EnergyBridge.WindowTrace
