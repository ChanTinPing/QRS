module

public import TrueFourCycleNativeOwnedPartitionIntegral
public import TrueFourCycleNativeHighSeedSixBridge
public import TrueFourCycleNativeConnectedPhysicalBraces
@[expose] public section

/-! The same raw tape measures the original physical-root brace
and the literal capped six rows. Exact comparison is on the common
raw-depth event; its complement is paid before integrating. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m : ℕ}

private theorem owned_true_brace_swapped_pointwise {d : ℕ} {os : List Offer}
    (label : Fin d ≃ OfferType os) (i : Fin d) (x : OfferType os × Fin 2 → ℝ) :
    hybrid (pointSwap i (braceTape label x)) d =
      fun j => braceTape label x (j,decide (j=i)) := by
  funext j
  have h : pointSwapIndex i (j,false) = (j,decide (j = i)) := by
    by_cases he : j = i
    · subst j
      simp [pointSwapIndex]
    · simp only [pointSwapIndex,he,decide_false]
      rw [Equiv.swap_apply_of_ne_of_ne]
      · intro hh; exact he (congrArg Prod.fst hh)
      · intro hh; exact he (congrArg Prod.fst hh)
  simp only [hybrid,j.isLt,if_true,pointSwap_apply,h]

set_option maxHeartbeats 11500000 in
theorem literal_native_raw_mark_eq_capped_brace
    (hi : ∀ U∈os,Eligible g U)
    (phys : OfferType os≃Fin m) (p : OfferType os) (q : ℕ)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ) :
    let P := actualPresentation Root g os B hi
    let F (j : Fin 3) := braceScanRoot P phys.symm q (r j) (t j)
    literalNativeRawSixMark phys p q r t x=
      activePassiveBrace (phys p) (F 0) (F 1) (F 2) (braceTape phys.symm (nativeFin2Tape x)) := by
  classical
  intro P F
  let Z := braceTape phys.symm (nativeFin2Tape x)
  let i := phys p
  let b (j : Fin 6) :=
    let Y := trueRawSixJob phys p r t x j
    (timed Y.get catalog nextCall q Y.root Y.cutoff).2
  let Y (j : Fin 6) : Fin m→ℝ := fun k=>
    match j.val with
    | 0 => hybrid Z m k
    | 1 => hybrid (pointSwap i Z) m k
    | _ => hybrid Z (i.val+(if j.val%2=0 then 1 else 0)) k
  have hClock (j : Fin 6) (a : Address Root g os B) :
      (queryClock phys.symm (Y j)∘P.kind) a=(trueRawSixJob phys p r t x j).get a := by
    change queryClock phys.symm (Y j) a.2.val=_
    unfold queryClock rosterClock
    rw [dif_pos a.2.property]
    change Y j (phys a.2)=x (a.2,(sixSelectorMode j).pick phys p a.2)
    have hZ (k : Fin m) (b : Bool) : Z (k,b)=x (phys.symm k,b) := by
      cases b <;> rfl
    have hSwap := owned_true_brace_swapped_pointwise phys.symm i (nativeFin2Tape x)
    fin_cases j
    · simp [Y,hybrid,hZ,sixSelectorMode,OrdinalPivotSelector.pick,scopedFullSelector]
    · have hSw := congrFun hSwap (phys a.2)
      change Y 1 (phys a.2)=Z (phys a.2,decide (phys a.2=i)) at hSw
      rw [hZ,Equiv.symm_apply_apply] at hSw
      simpa [i,sixSelectorMode,OrdinalPivotSelector.pick,scopedFullSelector] using hSw
    all_goals
      have hc (k : ℕ) : (!decide ((phys a.2).val<k))=decide (k≤(phys a.2).val) := by
        simp only [←decide_not,not_lt]
      simp [Y,hybrid,hZ,i,sixSelectorMode,OrdinalPivotSelector.pick,scopedPrefixSelector,not_lt,decide_not]
      apply congrArg (fun b : Bool=>x (a.2,b))
      first
      | exact hc ((phys p).val+1)
      | exact hc (phys p).val
  have hRead (j : Fin 6) : pathBoolWeight (b j)=F (sixSelectorRoot j) (Y j) := by
    unfold F braceScanRoot b
    have hClock' := funext (hClock j)
    rw [hClock']
    exact congrArg pathBoolWeight (congrArg Prod.snd
      (timed_forget (trueRawSixJob phys p r t x j).get catalog nextCall q _ _))
  unfold literalNativeRawSixMark
  rw [signedSixReadout_ofFn]
  change sixSignedScore b=activePassiveBrace i (F 0) (F 1) (F 2) Z
  unfold sixSignedScore activePassiveBrace leftDiff pivotDiff
  rw [hRead 0,hRead 1,hRead 2,hRead 3,hRead 4,hRead 5]
  rfl

set_option maxHeartbeats 16500000 in
theorem actual_high_native_capped_mark_eq_true_on_the_common_raw_gate
    {n : ℕ} {all : Finset Offer} {G : Graph} {T : Offer} {a eta : ℝ}
    (hG : NativeTerminalEndpoint n a all G) (hT : Eligible G T)
    (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ) (ht : ∀ j,t j≤1)
    (p : OfferType (seedDisabledCatalog all G T))
    (hLocal : BannedPrivateUpper G (seedDisabledCatalog all G T) (nativeTerminalDepth n)
      (nativeTerminalDepth n) (lowerCommonD n) eta (2+2*(17*40))) :
    let os := seedDisabledCatalog all G T
    let q := nativeTerminalDepth n
    let B := 2*q
    let A := nativeSeedSixHost all T hG hT roots t p hLocal
    let phys : OfferType os≃Fin (Fintype.card (OfferType os)) := Fintype.equivFin _
    let r (j : Fin 3) := nativeSeedScanRoot all B hT (roots j)
    let F (j : Fin 3) := physicalRootFunction A.label G (roots j).val (t j)
    let ν : Measure (RealKeys os Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    ∀ᵐ x ∂ν,seedSixRaw os q (nativeFin2Tape x) →
      literalNativeRawSixMark phys p q r t x=
        activePassiveBrace A.pivot (F 0) (F 1) (F 2) (braceTape A.label (nativeFin2Tape x)) := by
  classical
  intro os q B A phys r F ν
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : NoAtoms clockMeasure := by unfold clockMeasure; infer_instance
  have hNo : ∀ᵐ x ∂ν,∀ (j : Fin 3) (e : RealKeys os Bool),x e≠t j :=
    Filter.eventually_all.mpr (fun j=>Filter.eventually_all.mpr (fun e=>
      Measure.ae_eval_ne (fun _ : RealKeys os Bool=>clockMeasure) e (t j)))
  filter_upwards [iid_clock_coordinates_unit (I:=RealKeys os Bool),hNo] with x hUnit hNone hRaw
  let e (j : Fin 3) : HostEdge G := ⟨(roots j).val,List.mem_toFinset.mpr
    (eligible_iff_edges.mp hT _ (mem_faceEdges.mp (roots j).property))⟩
  have hEq := native_seed_marked_brace_eq_physical (B:=B) A.init hG.nodup
    (seed_disabled_catalog_nodup all G T) A.label A.pivot e t ht (nativeFin2Tape x) hRaw
    (fun z=>(hUnit _).2) (fun j z=>hNone j _)
  rw [literal_native_raw_mark_eq_capped_brace A.init]
  exact hEq

end
end JSP960.TrueFourCycle
