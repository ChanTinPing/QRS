module

public import SATEnergyPortCharge
public import SATEnergyFrameAtoms
@[expose] public section

/-! Cash the available sum using the two exact finite update identities.
The orientation of the weak test is opposite that of the target word. -/
noncomputable section
open scoped Classical NNReal BoundedContinuousFunction
open Finset MeasureTheory Response.ER Response.ER.Probe Response.SATGraph
namespace Response.SATModel.EnergyBridge.WindowTrace.Frame
open CensusReturn ReverseReport ReverseReport.PortHead
set_option maxHeartbeats 500000
variable {Y J : Type} [Fintype Y] [Countable J] (s : Frame Y)
    (u : s.colours → Option J) (v : ReportLaw s.colours)
    (hb : ReportLaw.Bary (newSample s).garden.p v)
    (hx : (newSample s).garden.Fixed v)
    (f : UnitTest s.colours) (g : CompactPosterior J →ᵇ ℝ)
    (hf : ∀ q : SimplexRow s.colours, 3 + f.val q.val = g (cutRow u q))

include hb hx hf in
theorem pay_clause (N : ℕ) :
    (∑ x : Fin s.u,∑ i : Fin 3,(3 + groupRead s.clType s.clauseWord
      (newSample s).garden.p (v true) f ⟨s.clType x,i⟩)) * (N:ℝ)⁻¹ =
    3 * ((s.u:ℝ) / N) * ∫ q,g q ∂(cutLaw u (v false) : Measure _) := by
  have h : 3 + avg (Probe.uniform (Fin s.u × Fin 3)) (fun j => s.readClause v f j.2) =
      ∫ q,g q ∂(cutLaw u (v false) : Measure _) := by
    rw [pull_integral u v false f g hf,hx,weakUpdate_clause s v hb]
  have e := pay s.u N (by simp) _ _ h
  rw [Fintype.sum_prod_type] at e
  simp_rw [group_clause]
  exact e

include hb hx hf in
theorem pay_variable (N : ℕ) :
    (∑ x : s.V,∑ i : Fin (s.deg x),(3 + groupRead (signType s.deg s.r) s.variableWord
      (newSample s).garden.p (v false) f ⟨signType s.deg s.r x,i⟩)) * (N:ℝ)⁻¹ =
    3 * ((s.u:ℝ) / N) * ∫ q,g q ∂(cutLaw u (v true) : Measure _) := by
  let : Nonempty (OrderedVariablePorts s.deg) := ⟨rightIndex s.deg s.l s.r s.matchCount 0⟩
  have h : 3 + avg (Probe.uniform (OrderedVariablePorts s.deg)) (s.readVariable v f) =
      ∫ q,g q ∂(cutLaw u (v true) : Measure _) := by
    rw [pull_integral u v true f g hf,hx,weakUpdate_variable s v hb]
  have hc : Fintype.card (OrderedVariablePorts s.deg) = s.u * 3 :=
    (Fintype.card_congr (rightIndex s.deg s.l s.r s.matchCount).symm).trans (Fintype.card_fin _)
  have e := pay s.u N hc _ _ h
  rw [Fintype.sum_sigma] at e
  simp_rw [group_variable]
  exact e

#print axioms pay_clause
#print axioms pay_variable
end Response.SATModel.EnergyBridge.WindowTrace.Frame
