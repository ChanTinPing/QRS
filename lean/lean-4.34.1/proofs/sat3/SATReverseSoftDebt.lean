module

public import SATReverseVariableSignalCost
public import SATReverseGenuineTravel
@[expose] public section

noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Response.SATModel.CensusReturn Filter Set
namespace Response.SATModel.ReverseReport

variable {d m n : ℕ} {Γ : SignedReports d}


open Response.ER Response.SATSign.Schur

theorem quiet_actual (d : ℕ) (r : MarkedPath) :
    clears (variableReadPanel d (bareFromHistory r,r)).1.2 ↔ completeLocalSafe r [] false := by
  constructor
  · intro h j hj he
    have H : (warningRead r [(false,j,false)] && warningRead r [(false,j,true)])=false := h ⟨j,hj⟩
    simp [show warningRead r [(false,j,false)]=true from he.1,
      show warningRead r [(false,j,true)]=true from he.2] at H
  · intro h j
    change (warningRead r [(false,j.val,false)] && warningRead r [(false,j.val,true)])=false
    have he : ¬(warningRead r [(false,j.val,false)]=true ∧
        warningRead r [(false,j.val,true)]=true) := h j.val j.isLt
    exact Bool.eq_false_iff.mpr (fun hd=>he (Bool.and_eq_true_iff.mp hd))

def armDebt (K : HalfReader d) (a : CountedReport WholeClauseHalf) :=
  min 1 (∑ j,realClauseGap K (a.2 j))

def actualDebt (K : HalfReader d) (p : WholeHalf) := armDebt K (recoverBareStar p).1

theorem debt_range (K : HalfReader d) (p : WholeHalf) : actualDebt K p ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (Finset.sum_nonneg fun _ _=>(gap_range _).1),min_le_left _ _⟩

theorem debt_meas (K : HalfReader d) : Measurable (actualDebt K) := by
  have hm : Measurable (armDebt K) := by
    apply measurable_of_sigma_components
    intro k
    change Measurable (fun a : Fin k → WholeClauseHalf=>min (1:ℝ) (∑ j,realClauseGap K (a j)))
    apply Measurable.min measurable_const
    exact Finset.measurable_fun_sum _ fun j _=> (measure_gapC K).comp (measurable_pi_apply j)
  exact hm.comp (measurable_fst.comp recoverBareStar_measurable)

theorem cost_if_quiet (K : HalfReader d) (p : WholeHalf) (r : MarkedPath)
    (h : clears (variableReadPanel d (p,r)).1.2) :
    variablePay K (p,r) = ENNReal.ofReal (actualDebt K p) := by
  unfold variablePay starPay
  simp only [priceAt,h,ite_true]
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ realClauseGap K ((recoverBareStar p).1.2 j) :=
    fun _ _=>(gap_range _).1
  rw [actualDebt,armDebt,ENNReal.ofReal_min,ENNReal.ofReal_one,ENNReal.ofReal_sum_of_nonneg hnn]
  rfl

theorem pay_soft_root (K : HalfReader d) (r : MarkedPath) (hl : historyLocallyLegal r) :
    miss (rootWarning r) (variablePay K (bareFromHistory r,r)) =
      {z | softRoot z}.indicator (fun _=>ENNReal.ofReal (actualDebt K (bareFromHistory r))) r := by
  have ht := hl [] (nil_mem_boundedAddresses 1 _)
  by_cases hs : softRoot r
  · have hz : rootWarning r = false :=
      Bool.eq_false_iff.mpr fun h=>(ht.1.mp h).1 hs.1
    rw [Set.indicator_of_mem (show r∈{z | softRoot z} from hs),hz]
    exact cost_if_quiet K _ _ ((quiet_actual d r).mpr hs.2)
  rw [Set.indicator_of_notMem (show r∉{z | softRoot z} from hs)]
  by_cases ha : clears (variableReadPanel d (bareFromHistory r,r)).1.2
  · have ha' := (quiet_actual d r).mp ha
    have ht' : rootWarning r = true := ht.1.mpr ⟨fun h=>hs ⟨h,ha'⟩,ha'⟩
    simp [miss,ht']
  · have he : variablePay K (bareFromHistory r,r) = 0 := by
      simp [variablePay,starPay,priceAt,ha]
    simp [he,miss]

#print axioms pay_soft_root
end Response.SATModel.ReverseReport
