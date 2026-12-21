module

public import SATEnergyFixedWindowStarClauseRows
public import SATEnergyWholeFlags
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

variable {Γ : SignedReports d} {f : Flag→ℝ} {err : ℕ→ℝ}

def cLink (i : Fin 3) (z : cWorld × MarkedTriple) := cFlag i (insideJoint z)

theorem cLink_preserve (i : Fin 3) : MeasurePreserving (cLink i) jointC edgeFlags := by
  have hh : MeasurePreserving flag (rootedClauseWarningLaw.prod (probeMeasure fairBitLaw))
      edgeFlags := ⟨flag_meas,rfl⟩
  exact (hh.comp (actualClauseSinglePort_preserving i)).comp inside_preserve

def cSum (f : Flag→ℝ) (z : cWorld × MarkedTriple) := ∑ i,f (cLink i z)

theorem cSum_int (hi : Integrable f edgeFlags) : Integrable (cSum f) jointC :=
  integrable_finsetSum _ fun i _ => (cLink_preserve i).integrable_comp_of_integrable hi

theorem cSum_eq (hf : Measurable f) (hi : Integrable f edgeFlags) :
    (∫ z,cSum f z ∂jointC) = 3 * ∫ z,f z ∂edgeFlags := by
  have h (i : Fin 3) : (∫ z,f (cLink i z) ∂jointC) = ∫ z,f z ∂edgeFlags := by
    rw [←(cLink_preserve i).map_eq,integral_map (cLink_preserve i).measurable.aemeasurable
      hf.aestronglyMeasurable]
  unfold cSum
  rw [integral_finsetSum (f:=fun i z=>f (cLink i z)) Finset.univ (fun i _ => (cLink_preserve i).integrable_comp_of_integrable hi)]
  simp [h]

set_option maxHeartbeats 700000 in
theorem clause_account (h : CountableFixed d Γ) (hf : Measurable f) (hi : Integrable f edgeFlags)
    {g : cWorld→ℝ} (hg : Integrable g groundC) (hp : clausePoint Γ f err g) :
    (∑' t,starCharge Γ true t) ≤ 3 * Boundary.density * (∫ z,f z ∂edgeFlags) +
      Boundary.density * (∫ x,g x ∂groundC) + Boundary.density * err 3 := by
  have hm : Measurable (cSum f) :=
    Finset.measurable_fun_sum _ fun i _ => hf.comp (cLink_preserve i).measurable
  have ha : Integrable (cSum f) (groundC ⊗ₘ cKernelReal) := cSum_int hi
  have hu := mean_fee hm ha
  have he := cSum_eq hf hi
  rw [jointC,Measure.integral_compProd ha] at he
  obtain ⟨hw,hc⟩ := true_clause_charge h
  have hb := integral_mono_ae hw ((hu.add hg).add (integrable_const (err 3))) hp
  rw [integral_add' (hu.add hg) (integrable_const (err 3)),integral_add' hu hg,
    he,integral_const,probReal_univ,one_smul] at hb
  rw [clause_charge,hc]
  linarith only [mul_le_mul_of_nonneg_left hb Boundary.density_pos.le]

#print axioms clause_account
end Response.SATModel.ReverseReport.Cavity
