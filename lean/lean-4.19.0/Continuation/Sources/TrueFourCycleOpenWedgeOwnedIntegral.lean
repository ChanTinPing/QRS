module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeOldEnrollment
public import TrueFourCycleOpenWedgeCfgCompare
public import TrueFourCycleNativeConeOldEnrollment
public import TrueFourCycleNativeRawOwnedCell
@[expose] public section

/-! The canonical six raw sweeps, filtered by the actual old owner,
have the same integral as the early-stopped clean catalogue score.
Consequently the observable owner combines with signed exterior
pricing; it is not an extra conditioning of the mark distribution. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B q n row L v m dOrd : ℕ}
variable {xs : Fin (L+1)↪ℕ} {ban : Finset Offer} {κ : ℝ}

def nativePhysicalConeOwned_open_wedge (y : OpenWedgeNativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q)
    (n:=n) (row:=row) (v:=v) (xs:=xs) (ban:=ban) (κ:=κ))
    (phys : OfferType os≃Fin m) (T : OfferType os) (x : RealKeys os Bool→ℝ) : ℝ :=
  let P := actualPresentation Root g os B y.init
  let seed := conePathCore v xs
  let seen := conePathVertices v xs
  let U := scopedCatalogueAnswerHistory catalog seed ban q (sixGroupedPhysicalStages phys T y.r y.t)
  let guard := sequenceGuard (fun z=>extraSnapshot P seed seen z=∅)
  let stop := U.stopAtMarkerGuard guard []
  ownedCompletedSixScore (fun z=>seen⊆advance P (nativeConeOriginalSeen_open_wedge v xs) z)
    (stop.run (x∘scopedReplayClockPhysical ban))

set_option maxHeartbeats 17000000 in
theorem native_physical_cone_owned_measurable_open_wedge [Fintype Root]
    (y : OpenWedgeNativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q)
      (n:=n) (row:=row) (v:=v) (xs:=xs) (ban:=ban) (κ:=κ))
    (phys : OfferType os≃Fin m) (T : OfferType os) :
    Measurable (nativePhysicalConeOwned_open_wedge y phys T) := by
  classical
  let P := actualPresentation Root g os B y.init
  let seed := conePathCore v xs
  let seen := conePathVertices v xs
  let Js := sixGroupedPhysicalStages phys T y.r y.t
  let U := scopedCatalogueAnswerHistory catalog seed ban q Js
  let own (z : List (Action (Call Root g os B) (Address Root g os B))) :=
    seen⊆advance P (nativeConeOriginalSeen_open_wedge v xs) z
  let k (x : RealKeys os Bool→ℝ) : ScopeKeys g os B ban Bool→ℝ := x∘scopedReplayClockPhysical ban
  let guard := sequenceGuard (fun z=>extraSnapshot P seed seen z=∅)
  let stop := U.stopAtMarkerGuard guard []
  have hE := scoped_catalogue_answer_history_observable (Root:=Root) catalog seed ban q Js k
    (fun u=>measurable_pi_apply (scopedReplayClockPhysical ban u))
  have hS := marker_guard_preserves_fibers guard k [] U hE
  intro A _
  have hEvent := hS.event (fun z=>ownedCompletedSixScore own (z.1.map observedMarker,z.2)∈A)
  convert hEvent using 1
  ext x
  change ownedCompletedSixScore own (stop.run (k x))∈A↔
    ownedCompletedSixScore own ((stop.observedRun (k x)).1.map observedMarker,
      (stop.observedRun (k x)).2)∈A
  rw [observed_run_markers_eq_actual stop (k x)]

set_option maxHeartbeats 23000000 in
theorem actual_integral_native_cone_owned_eq_clean_open_wedge [Fintype Root]
    (y : OpenWedgeNativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q)
      (n:=n) (row:=row) (v:=v) (xs:=xs) (ban:=ban) (κ:=κ))
    (hV : ∀ i,v≠xs i) (hL : 2≤L) (hB : 0<B) (hq : q≤B)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin dOrd)
    (T : OfferType os) :
    let ν : Measure (RealKeys os Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    (∫ x,nativePhysicalConeOwned_open_wedge y phys T x ∂ν) =
      ∫ x,declaredPhysicalCoreClean y.init (conePathCore v xs) (conePathVertices v xs)
        ban phys T q y.r y.t x ∂ν := by
  classical
  intro ν
  let P := actualPresentation Root g os B y.init
  let seed := conePathCore v xs
  let seen := conePathVertices v xs
  let Q := ScopeKeys g os B ban Bool
  let K := RealKeys os Bool
  let W : Measure (Tape Q K ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  let own (z : List (Action (Call Root g os B) (Address Root g os B))) :=
    seen⊆advance P (nativeConeOriginalSeen_open_wedge v xs) z
  let Right (x : Tape Q K ℝ) : K→ℝ := fun a=>x (.inr a)
  have hR : MeasurePreserving Right W ν :=
    clock_marginal_embedding clockMeasure ⟨Sum.inr,Sum.inr_injective⟩
  have hOw := actual_clean_axis_owned_integral_eq_clean_integral y.init seed seen ban y.canonical
    y.induced y.hBan phys localOrd T q hB hq y.r y.t (fun j=>(y.roots j).1)
    (fun j=>(y.roots j).2) y.singleFocus own
  have hFix := hOw (fun x u hRaw hClean hRead hNon=>
    actual_clean_nonzero_cone_owner_enrolls_old_open_wedge y hV hL hB hq phys localOrd T x u hClean hRead hRaw hNon)
  have hLMeas := native_physical_cone_owned_measurable_open_wedge y phys T
  have hRMeas := declared_physical_core_clean_measurable y.init seed seen ban phys T q y.r y.t
  have hLeft := effective_integral_under_measure_preserving hR _ hLMeas
  have hRight := effective_integral_under_measure_preserving hR _ hRMeas
  rw [←hLeft,←hRight]
  exact hFix

set_option maxHeartbeats 18000000 in
theorem actual_owned_cone_integral_error_two_costs_open_wedge [Fintype Root]
    (y : OpenWedgeNativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q)
      (n:=n) (row:=row) (v:=v) (xs:=xs) (ban:=ban) (κ:=κ))
    (hV : ∀ i,v≠xs i) (hL : 2≤L) (hMax : L≤2*q) (hB : 0<B) (hq : q≤B)
    (ht : ∀ i,y.t i≤1) (phys : OfferType os≃Fin m)
    (localOrd : EffectiveScopedBase g os B ban≃Fin dOrd) :
    let W : Measure (ScopeKeys g os B ban Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let ν : Measure (RealKeys os Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    |(1/2:ℝ)*(∑ T : OfferType os,∫ x,nativePhysicalConeOwned_open_wedge y phys T x ∂ν)-y.effectiveScore|≤
      (1/2:ℝ)*(∑ u : EffectiveScopedBase g os B ban,
        (W (effectiveCoreExteriorEvent y.init (conePathCore v xs) (conePathVertices v xs)
          ban phys localOrd q y.r y.t u)).toReal)+nativeConeCellCost q row L := by
  classical
  intro W ν
  have hInd := actual_native_cone_cfg_error_le_roster_cost_open_wedge y hV hL hMax ht phys localOrd
  have hCell := declared_core_signed_sum_error_le_exact_exterior_mass y.init
    (conePathCore v xs) (conePathVertices v xs) ban y.canonical y.induced y.hBan phys localOrd
    q hB hq y.r y.t (fun j=>(y.roots j).1) (fun j=>(y.roots j).2) y.singleFocus
  have hEq (T : OfferType os) :
      (∫ x,nativePhysicalConeOwned_open_wedge y phys T x ∂ν) =
        ∫ x,declaredPhysicalCoreClean y.init (conePathCore v xs) (conePathVertices v xs)
          ban phys T q y.r y.t x ∂ν :=
    actual_integral_native_cone_owned_eq_clean_open_wedge y hV hL hB hq phys localOrd T
  simp_rw [hEq]
  let A := ∑ T : OfferType os,∫ x,declaredPhysicalCoreClean y.init (conePathCore v xs)
    (conePathVertices v xs) ban phys T q y.r y.t x ∂ν
  let B := ∑ u : EffectiveScopedBase g os B ban,∫ x,declaredEffectiveCoreBrace ban phys localOrd q y.r y.t u x ∂W
  calc
    |(1/2:ℝ)*A-y.effectiveScore|≤|(1/2:ℝ)*(A-B)|+|(1/2:ℝ)*B-y.effectiveScore| := by
      convert abs_add_le ((1/2:ℝ)*(A-B)) ((1/2:ℝ)*B-y.effectiveScore) using 2
      ring
    _≤_ := by
      rw [abs_mul,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
      exact add_le_add (mul_le_mul_of_nonneg_left hCell (by norm_num)) hInd

end
end JSP960.TrueFourCycle
