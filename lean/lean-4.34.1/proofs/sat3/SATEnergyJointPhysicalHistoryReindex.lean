module

public import SATEnergyJointGraftActualEdge
public import SATEnergyPhysicalHistoryReindex
@[expose] public section

/-! The selected source history can be moved back to its true original
named position by a simultaneously measurable physical address
permutation on each finite Poisson layer. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter
namespace Response.SATModel.EnergyBridge

def reindexLiteralCode (n : ℕ) (π : Equiv.Perm (Fin n)) (r : MarkedPath)
    (d : ℕ) (z : HalfAddress) : TrueAddressCode :=
  subAddressCode (z.1,if z.1 then oppReindex_nat n π z.2.1 else z.2.1,z.2.2) (r (d+1)).2

theorem reindexLiteralCode_measurable (n : ℕ) (π : Equiv.Perm (Fin n)) (d : ℕ) (z : HalfAddress) :
    Measurable (fun r=>reindexLiteralCode n π r d z) :=
  (measurable_of_countable (subAddressCode _)).comp (measurable_snd.comp (measurable_pi_apply _))

theorem reindex_childCode_eq (p : WholeStar) (π : Equiv.Perm (Fin p.1.1)) (r : MarkedPath) (d : ℕ) :
    childCodesAt (gatherStar (reindexOppStar p π)) d (oppReindexReports p π
      (decodeActualChildren (gatherStar p) r)) =
        codeFamilyFrom _ (reindexLiteralCode p.1.1 π r d) := by
  funext c
  rcases c with ⟨s,j,b⟩
  cases s
  · rfl
  · have he : j.val<p.1.1 := j.isLt
    change subAddressCode (true,(π j).val,b) (r (d+1)).2 =
      subAddressCode (true,oppReindex_nat p.1.1 π j.val,b) (r (d+1)).2
    rw [oppReindex_nat,dite_eq_left he]
    rfl

theorem actualHistoryReindex_as_codes (p : WholeStar) (π : Equiv.Perm (Fin p.1.1)) (r : MarkedPath) :
    actualHistoryReindex p π r =
      arbitraryCodeAssembly (gatherStar (reindexOppStar p π)) (reindexLiteralCode p.1.1 π r) := by
  funext d
  cases d <;> simp only [actualHistoryReindex,assembledHalf,arbitraryCodeAssembly,reindex_childCode_eq]

abbrev OldArmLayer (n : ℕ) := (Fin n→WholeClauseHalf)×CountedReport WholeClauseHalf

abbrev starFromLayer (n : ℕ) (w : OldArmLayer n) : WholeStar := (⟨n,w.1⟩,w.2)

theorem starFromLayer_measurable (n : ℕ) : Measurable (starFromLayer n) :=
  ((measurable_sigma_mk_of n).comp measurable_fst).prodMk measurable_snd

def reindexLayer (n : ℕ) (π : Equiv.Perm (Fin n)) (w : OldArmLayer n) : OldArmLayer n :=
  (w.1 ∘ π,w.2)

theorem reindexLayer_measurable (n : ℕ) (π : Equiv.Perm (Fin n)) :
    Measurable (reindexLayer n π) :=
  (Measurable.of_eval (fun i=>(measurable_pi_apply (π i)).comp measurable_fst)).prodMk measurable_snd

theorem actualHistoryReindex_onLayer_measurable (n : ℕ) (π : Equiv.Perm (Fin n)) :
    Measurable (fun w : OldArmLayer n × MarkedPath=>actualHistoryReindex (starFromLayer n w.1) π w.2) := by
  have he : (fun w : OldArmLayer n × MarkedPath=>actualHistoryReindex (starFromLayer n w.1) π w.2) =
      fun w=>arbitraryCodeAssembly (gatherStar (reindexOppStar (starFromLayer n w.1) π))
        (reindexLiteralCode n π w.2) :=
    funext (fun w=>actualHistoryReindex_as_codes (starFromLayer n w.1) π w.2)
  rw [he]
  have hP : Measurable (fun w : OldArmLayer n × MarkedPath=>
      gatherStar (reindexOppStar (starFromLayer n w.1) π)) :=
    (gatherStar_measurable.comp ((starFromLayer_measurable n).comp (reindexLayer_measurable n π))).comp measurable_fst
  exact arbitraryCodeAssembly_measurable hP
    (fun d a=>(reindexLiteralCode_measurable n π d a).comp measurable_snd)

#print axioms actualHistoryReindex_onLayer_measurable
end Response.SATModel.EnergyBridge
