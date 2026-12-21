module

public import SATEnergyFixedWindowRoster
@[expose] public section

/-! Two orientations of the variable gate. Each has exactly the same
payoff as the corresponding physical variable, including the read
at every slot except the entrance. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

open ReverseReport
variable {k : ℕ}

def addrR (s : Bool) (v : RootVariableWorld) (i : ℕ) :=
  if s then v.1.2.1+i else i

theorem addrR_m (s : Bool) (i : ℕ) : Measurable (fun v => addrR s v i) := by
  cases s
  · exact measurable_const
  · exact (countedDegreeNat_measurable.comp (measurable_snd.comp measurable_fst)).add measurable_const

theorem lengthR_m (s : Bool) : Measurable (lengthR s) :=
  ((countedDegreeNat_measurable.comp (originalSignArm_measurable (!s))).comp measurable_fst).add
    ((countedDegreeNat_measurable.comp (originalSignArm_measurable s)).comp measurable_fst)

def gateR (k : ℕ) (P : RootGate) (G : Fin k → UnitProbe) (s : Bool)
    (i : ℕ) (v : RootVariableWorld) : ℝ :=
  if rootAccept k P (namedR s 0 (v,addrR s v i)) then
    ∏ j : Fin (lengthR s v), if j.val=addrR s v i then 1
      else (extendProbe G j.val (streamR s v j.val)).val
  else 0

theorem gateR_m (P : RootGate) {G : Fin k → UnitProbe} (h : ∀ j, Measurable (G j))
    (s : Bool) (i : ℕ) : Measurable (gateR k P G s i) := by
  have hm : Measurable (fun v => rootAccept k P (namedR s 0 (v,addrR s v i))) :=
    (measurable_of_countable (rootAccept k P)).comp ((namedR_m s 0).comp (measurable_id.prodMk (addrR_m s i)))
  refine Measurable.ite (hm.eq measurable_const).setOf ?_ measurable_const
  let T := fun w : RootVariableWorld × ℕ => ∏ j : Fin w.2, if j.val=addrR s w.1 i then 1
    else (extendProbe G j.val (streamR s w.1 j.val)).val
  have ht : Measurable T := by
    apply measurable_from_prod_countable_left
    intro n
    change Measurable (fun v : RootVariableWorld => ∏ j : Fin n, if j.val=addrR s v i then 1
      else (extendProbe G j.val (streamR s v j.val)).val)
    apply Finset.measurable_prod
    intro j _
    refine Measurable.ite (measurable_const.eq (addrR_m s i)).setOf measurable_const ?_
    exact measurable_subtypeVal.comp ((extendProbe_measurable h j.val).comp (streamR_m s j.val))
  exact ht.comp (measurable_id.prodMk (lengthR_m s))

theorem gateR_b (P : RootGate) (G : Fin k → UnitProbe) (s : Bool) (i : ℕ) (v : RootVariableWorld) :
    gateR k P G s i v ∈ Icc (0:ℝ) 1 := by
  unfold gateR
  split
  · refine ⟨Finset.prod_nonneg (fun j _ => ?_), Finset.prod_le_one₀ (fun j _ => ?_) (fun j _ => ?_)⟩
    · split; exact zero_le_one; exact (extendProbe G j.val (streamR s v j.val)).property.1
    · split; exact zero_le_one; exact (extendProbe G j.val (streamR s v j.val)).property.1
    · split; exact le_rfl; exact (extendProbe G j.val (streamR s v j.val)).property.2
  · exact ⟨le_rfl,zero_le_one⟩

theorem gateR_pos (P : RootGate) (G : Fin k → UnitProbe) (j : ℕ) (v : RootVariableWorld) :
    gateR k P G true j v = varGate k P G (v,v.1.2.1+j) := by
  unfold gateR varGate retain trueVariableVector
  rw [Finset.prod_filter]
  simp only [variableGate,Function.comp_apply,ne_eq,ite_not]
  rfl

theorem gateR_neg (P : RootGate) (G : Fin k → UnitProbe) (p : WholeStar)
    (r : ChildHistoryFamily (gatherStar p)) (j : ℕ) :
    gateR k P G false j (p.swap,assembledHalf _ (swapStarChildReports p r)) =
      varGate k P G ((p,assembledHalf _ r),j) := by
  let v : RootVariableWorld := (p,assembledHalf _ r)
  let u : RootVariableWorld := (p.swap,assembledHalf _ (swapStarChildReports p r))
  have he (i : ℕ) : streamR false u i = actualVariableNamedStream (v,i) := by
    exact Subtype.ext (funext fun d => congrArg atPortLabel (namedR_swap d p r i))
  change gateR k P G false j u = varGate k P G (v,j)
  unfold gateR varGate retain trueVariableVector
  rw [Finset.prod_filter, show addrR false u j=j from rfl,show lengthR false u = actualVariableDegree v from rfl,
    show namedR false 0 (u,j) = actualVariableNamedRead 0 (v,j) from namedR_swap 0 p r j]
  simp_rw [he]
  simp only [variableGate,Function.comp_apply,ne_eq,ite_not]

#print axioms gateR_neg
#print axioms gateR_m
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
