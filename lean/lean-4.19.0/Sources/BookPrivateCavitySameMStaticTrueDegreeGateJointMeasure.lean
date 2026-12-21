module

public import BookPrivateCavitySameMStaticTrueDegreeGateActualClockSurvival
public import BookPrivateCavitySameMStaticTrueDegreeGateProductClock
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical ENNReal BigOperators
noncomputable section

def degreeGateHostBitLaw (G : DegreeGateCoverChart) (τ : Offer) (a : ℝ≥0∞) :
    Measure ({t // t∈G.roster}→Bool) :=
  Measure.pi (fun t=>degreeGateBitLaw (if G.physical t.1=τ then a else 0))

def degreeGateHostRankLaw (G : DegreeGateCoverChart) :
    Measure ({t // t∈G.roster}→ℝ) := Measure.pi (fun _=>clockMeasure)

def degreeGateJointCollapsed (G : DegreeGateCoverChart)
    (x : ({t // t∈G.roster}→Bool)×({t // t∈G.roster}→ℝ)) :
    {t // t∈G.roster}→ℝ := fun t=>if x.1 t then 0 else x.2 t

theorem degree_gate_collapse_joint_measurable (G : DegreeGateCoverChart) :
    Measurable (degreeGateJointCollapsed G) := by
  apply measurable_pi_lambda
  intro t
  change Measurable (fun x : ({t // t∈G.roster}→Bool)×({t // t∈G.roster}→ℝ)=>degreeGateCollapseBit (x.1 t,x.2 t))
  exact measurable_degree_gate_collapse.comp
    (((measurable_pi_apply t).comp measurable_fst).prodMk ((measurable_pi_apply t).comp measurable_snd))

theorem degree_gate_joint_collapse_measure (G : DegreeGateCoverChart) (τ : Offer) (a : ℝ≥0∞) (ha : a≤1) :
    Measure.map (degreeGateJointCollapsed G)
      ((degreeGateHostBitLaw G τ a).prod (degreeGateHostRankLaw G)) =
      Measure.pi (fun t : {t // t∈G.roster}=>degreeGateFixedTypeClock τ a (G.physical t.1)) := by
  let I := {t // t∈G.roster}
  let w (j : I) := if G.physical j.1=τ then a else 0
  have hw (j : I) : w j≤1 := by simp only [w]; split_ifs <;> simp_all
  letI : ∀ i,Fact (w i≤1) := fun i=>⟨hw i⟩
  letI : ∀ i,IsProbabilityMeasure (degreeGateBitLaw (w i)) := fun i=>inferInstance
  letI : ∀ i,SigmaFinite (degreeGateBitLaw (w i)) := fun i=>inferInstance
  letI : ∀ _ : I,SigmaFinite clockMeasure := fun _=>inferInstance
  have hm := measurePreserving_arrowProdEquivProdArrow Bool ℝ I (fun i=>degreeGateBitLaw (w i))
    (fun _=>clockMeasure)
  change Measure.map (degreeGateJointCollapsed G) ((Measure.pi fun i=>degreeGateBitLaw (w i)).prod
    (Measure.pi fun _ : I=>clockMeasure))=_
  rw [←hm.map_eq,Measure.map_map (degree_gate_collapse_joint_measurable G) hm.measurable]
  exact degree_gate_clock_product_collapse w hw

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
