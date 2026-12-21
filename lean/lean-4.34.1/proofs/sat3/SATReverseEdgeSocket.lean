module

public import SATEnergyLocalComparison
public import SATEnergyEntropyPair
@[expose] public section

/-! XXVI (8): physical socket experiment. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory Filter Set Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport.Cavity
open ER Reveal
variable {d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}


local instance : IsProbabilityMeasure Vground := by unfold Vground;infer_instance
local instance : IsProbabilityMeasure Cground := by unfold Cground;infer_instance

abbrev Point := BareTriple × Bool
def pointLaw := clauseBareLaw.prod (probeMeasure fairBitLaw)
instance pointProb : IsProbabilityMeasure pointLaw := by unfold pointLaw; infer_instance

def vp (x : Point) := (x.1.1,x.2)
def cp (x : Point) := x.1.2

theorem split_socket : MeasurePreserving (fun x=> (vp x,cp x)) pointLaw (Vground.prod Cground) := by
  have h := (measurePreserving_prodAssoc (probeMeasure fairBitLaw) wholeBareLaw Cground).symm.comp
    (Measure.measurePreserving_swap (μ:=clauseBareLaw) (ν:=probeMeasure fairBitLaw))
  have g : MeasurePreserving (Prod.map Prod.swap id)
      (((probeMeasure fairBitLaw).prod wholeBareLaw).prod Cground) (Vground.prod Cground) := by
    refine ⟨measurable_swap.prodMap measurable_id,?_⟩
    rw [←Measure.map_prod_map _ _ measurable_swap measurable_id,Measure.prod_swap,Measure.map_id]
    rfl
  exact g.comp h

def edgeBits (i : Bool × Bool) : Fin 2 → Bool := ![i.2,i.1]
def edgeMask (i : Bool × Bool) : ℝ := if i.1 && i.2 then 0 else 1

theorem edge_partition (x : Fin 2→UnitInterval) :
    Trial.partition edgeBits edgeMask x = 1 - (x 1).val * (x 0).val := by
  simp [Trial.partition,Fintype.sum_prod_type,Fintype.univ_bool,edgeBits,edgeMask,
    Trial.weights,Fin.prod_univ_two,wt]
  ring

theorem edge_table (x : Fin 2→UnitInterval) (i : Bool × Bool) :
    socketBitLaw (x 1).val (x 0).val i.1 i.2 =
      edgeMask i * Trial.weights x (edgeBits i) / Trial.partition edgeBits edgeMask x := by
  rw [edge_partition]
  obtain ⟨i,j⟩ := i
  cases i <;> cases j <;>
    simp [Trial.weights,Fin.prod_univ_two,edgeBits,edgeMask,socketBitLaw,bitMass,compat,wt,
      div_eq_mul_inv,mul_comm]

theorem socket_mass (i : Bool × Bool) : ∀ᵐ p ∂clauseBareLaw,
    socketMass p i = socketBitLaw (edgeX p) (edgeY p) i.1 i.2 := by
  by_cases h : i.1=true ∧ i.2=true
  · filter_upwards [clauseLegalMeasure_actual] with p hp
    have hE : variableBitEvent true ×ˢ clauseBitEvent true = allFalseMarks := by
      ext z
      exact and_congr_right fun _=>Bool.and_eq_true_iff
    rw [socketMass,Measure.real,h.1,h.2,hE,hp _ allFalseMarks_measurable,
      Set.inter_compl_self,measure_empty,ENNReal.zero_div,ENNReal.toReal_zero]
    rfl
  · filter_upwards [actualEdgeBitPair_mass _ _ h,rawClauseKernel_normalizer] with p hp hz
    have hz' : 0 < 1-edgeX p*edgeY p := by simpa only [edgeX,edgeY,mul_assoc] using hz.2
    rw [socketMass,Measure.real,hp,ENNReal.toReal_ofReal]
    have hc : (i.1 && i.2) = false := by
      exact Bool.eq_false_iff.mpr (fun q=>h (Bool.and_eq_true_iff.mp q))
    rw [socketBitLaw_active hc]
    exact mul_nonneg (mul_nonneg (bitMass_mem (edgeX_mem p) _).1
      (bitMass_mem (edgeY_mem p) _).1) (inv_nonneg.mpr hz'.le)

#print axioms split_socket
#print axioms socket_mass
end Response.SATModel.ReverseReport.Cavity
