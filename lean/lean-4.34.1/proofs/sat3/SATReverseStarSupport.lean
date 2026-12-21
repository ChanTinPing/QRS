module

public import SATReverseJoinedStarTV
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {Γ : SignedReports d}

theorem clears_actual (d : ℕ) (r : MarkedPath) :
    clears (variableReadPanel d (bareFromHistory r,r)).2.2 ↔ completeLocalSafe r [] true := by
  constructor
  · intro h j hj he
    have H : (warningRead r [(true,j,false)] && warningRead r [(true,j,true)])=false := h ⟨j,hj⟩
    simp [show warningRead r [(true,j,false)]=true from he.1,
      show warningRead r [(true,j,true)]=true from he.2] at H
  · intro h j
    change (warningRead r [(true,j.val,false)] && warningRead r [(true,j.val,true)])=false
    have he : ¬(warningRead r [(true,j.val,false)]=true ∧
        warningRead r [(true,j.val,true)]=true) := h j.val j.isLt
    exact Bool.eq_false_iff.mpr (fun hd=>he (Bool.and_eq_true_iff.mp hd))

theorem readPanel_meas (d : ℕ) : Measurable (variableReadPanel d) :=
  measurable_swap.comp ((starPanel_measurable d).comp
    ((recoverBareStar_measurable.comp measurable_fst).prodMk measurable_snd))

theorem clears_miss (d : ℕ) :
    ∀ᵐ z ∂variableCavityRecordLaw,
      rootWarning z.2=false → clears (variableReadPanel d z).2.2 := by
  let _ : MeasurableSingletonClass (ArmPanel d) := countedReport_singleton
  have hm : Measurable (fun z : VariableRecord =>
      rootWarning z.2=false → clears (variableReadPanel d z).2.2) :=
    (measurable_of_countable (fun z : Bool × StarPanel d => z.1=false → clears z.2.2.2)).comp
      ((rootWarning_measurable.comp measurable_snd).prodMk (readPanel_meas d))
  rw [variableCavityRecordLaw,halfFullKernel_exact]
  apply (ae_map_iff (bareFromHistory_measurable.prodMk measurable_id).aemeasurable hm.setOf).mpr
  filter_upwards [jointBareWarningLaw_all_local_legal] with r hr
  intro hz
  apply (clears_actual d r).mpr
  have hl := hr [] (nil_mem_boundedAddresses 1 _)
  by_contra h
  exact Bool.false_ne_true (hz.symm.trans (hl.1.mpr ⟨h,hl.2.resolve_left h⟩))

def starPay (K : HalfReader d) (P : StarPanel d) :=
  min 1 (∑ j, priceAt K P.1.2 P.2.2 j)

def variablePay (K : HalfReader d) (z : VariableRecord) :=
  starPay K (variableReadPanel d z)

theorem variablePay_meas (K : HalfReader d) : Measurable (variablePay K) := by
  let _ : MeasurableSingletonClass (ArmPanel d) := countedReport_singleton
  exact (measurable_of_countable _).comp (readPanel_meas d)

theorem FullReader.slot_cost (E : FullReader Γ) (K : HalfReader d)
    (u : Bool) (c c' : ClausePanel d) (h : c.2=false) (h' : c'.2=true)
    (P : StarPanel d) (hy : clears P.2.2) (i : Fin (P.1.1+1)) :
    ENNReal.ofReal (jointEventTV
      (E.childRead (canonical K) false (readPanelAt d u c P i.val))
      (E.childRead (canonical K) false (readPanelAt d u c' P i.val))) ≤ starPay K P := by
  refine le_min ?_ ?_
  · exact (ENNReal.ofReal_le_ofReal (jointEventTV_le_one ..)).trans ENNReal.ofReal_one.le
  · obtain ⟨⟨m,x⟩,⟨n,y⟩⟩ := P
    exact E.variable_leaf K u x y hy i c c' h h'

#print axioms clears_miss
#print axioms FullReader.slot_cost
end Response.SATModel.ReverseReport
