module

public import SATReverseStarAssembly
public import SATEnergyFittedPrice
public import SATReverseProducts
public import SATReverseOneSidedComplete
@[expose] public section

/-! XXVI (8): the compatible star experiments. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER Reveal
variable {d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}

open WindowTrace.FixedBank.Palm
variable {m n : ℕ}

namespace Budget
open WindowTrace

set_option maxHeartbeats 720000 in
theorem close (va : VarAccount) (ca : ClauseAccount) (hp : BothPoints) : VertexEstimate := by
  intro ε he
  have hd := Boundary.density_pos
  let θ := ε / (2+10*Boundary.density)
  have hθ : 0 < θ := by unfold θ;positivity
  have hpay : θ * (2+10*Boundary.density) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨M,hm,hcut⟩ := cutoff hθ
  obtain ⟨C,hC,h⟩ := hp _ hθ M
  obtain ⟨δ,hδ,hedge⟩ := edge_join _ hθ
  have ho : 0 < C + 1 := by positivity
  refine ⟨min δ (θ / (C+1)),lt_min hδ (div_pos hθ ho),?_⟩
  filter_upwards [hedge] with d hh
  intro Γ hb K hk
  obtain ⟨ν,κ,⟨A⟩,⟨B⟩,ha,hb'⟩ := K.lifts
  refine ⟨ν,κ,⟨A⟩,⟨B⟩,ha,hb',?_⟩
  have hl (s : Bool) : C * reportError hb.fixed K.read s ≤ θ := by
    refine (mul_le_mul_of_nonneg_left ((hk s).trans (min_le_right _ _)) hC).trans ?_
    rw [←mul_div_assoc]
    exact (div_le_iff₀ ho).mpr (by linarith)
  have hn := hh Γ hb.fixed K (fun s=>(hk s).trans (min_le_left _ _)) ν κ A B
  exact (bid va ca hb.fixed A B hθ hm hcut (h hb K A B) hl hn).trans_eq (congrArg _ hpay)

theorem quote_actual (va : VarAccount) (ca : ClauseAccount) (hp : BothPoints) :
    Redraw.PriceOffer newDraw :=
  fitted_price singleSide_actual products_actual (close va ca hp)

#print axioms close
#print axioms quote_actual
end Budget
end Response.SATModel.ReverseReport.Cavity
