module

public import Response.SATGraph.Recoding
public import Response.SATModel.Proper
@[expose] public section

/-!
# Strictly subcritical ordinary formulas

The planting need only be built at the single reference density b, and
only on a diagonal. At every strictly smaller density the conclusion is
for every sequence of sample sizes in either proper model.
-/

open scoped Topology
open Filter Response.SATModel
namespace Response.SATGraph

theorem PermPlanting.strict {a b : ℝ} (W : PermPlanting b 0)
    (ha : 0 ≤ a) (hab : a < b) (hb : b < 8)
    {m : ℕ → ℕ} (hm : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 a)) (u : Bool) :
    Tendsto (fun n => properSat u n (m n)) atTop (𝓝 1) := by
  have h := ha.trans_lt hab
  exact proper_lower ha hab hb hm ((W.recode h).zero_energy h.le) u

end Response.SATGraph
