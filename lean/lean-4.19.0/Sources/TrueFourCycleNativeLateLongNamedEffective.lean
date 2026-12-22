module

public import TrueFourCycleNativeLateLongNamedCover
public import TrueFourCycleNativeLateOrdinaryEffectiveLoss
@[expose] public section

/-! At a named pivot, one bad raw event pays for the gap between
the true effective stop and the fine low-raw named certificate. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open AnnotatedProgram MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m d : ℕ}
local instance (ban : Finset Offer) : DecidableEq (RealRoutedEffectiveAddress Root g os ban B) := Classical.decEq _
local instance (ban : Finset Offer) : DecidableEq (EffectiveScopedBase g os B ban) := Classical.decEq _

def namedEffectiveStoppedBraceLoss
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (q : ℕ) (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (y : OfferType os) : Set (ScopeKeys g os B ban Bool→ℝ) :=
  let u : EffectiveScopedBase g os B ban := .inl y
  let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
  let num := groupedClockOrdinal raw phys localOrd
  let Js := sixGroupedPhysicalStages phys (raw u) r t
  let P := actualPresentation Root g os B hinit
  let good := fun xs=>extraSnapshot P seed seen xs=∅
  let E := (scopedCatalogueAnswerHistory (logicalEffectiveCatalog ban) seed ban q Js).stopAtMarkerGuard
    (sequenceGuard good) []
  let f (j : Fin 3) := routedBraceScore ban num q (r j) (t j)
  {x | (∃ mark,(E.run x).2=.inr mark) ∧
    activePassiveBrace (num u) (f 0) (f 1) (f 2) (ordinalMasterTape num x)≠0}

set_option maxHeartbeats 15000000 in
theorem actual_named_effective_raw_complement
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (q row : ℕ) (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hFocus : ∀ j,(physicalCall (r j)).focus⊆seed)
    (hStart : ∀ j,(r j).history.back=[])
    (hSup : ∀ j,supportedFocus (r j))
    (hw : ∀ T∈os.toFinset,Eligible g T)
    (hV : ∀ T∈(trimOffers os ban).toFinset,Eligible g T)
    (hW : ∀ e,((physicalCatalog g os.toFinset hw).offers e).card≤row)
    (hX : ∀ e,((physicalCatalog g (trimOffers os ban).toFinset hV).offers e).card≤row) :
    ∀ y : OfferType os,
    let μ : Measure (ScopeKeys g os B ban Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    (μ (namedEffectiveStoppedBraceLoss hinit seed seen ban phys localOrd q r t y)).toReal≤
      (μ (longNamedRejectedEvent hinit seed seen ban phys localOrd q r t y)).toReal +
        6*(6*(row:ℝ))^q/(q.factorial:ℝ) := by
  classical
  intro y μ
  let O := ScopeKeys g os B ban Bool
  let U := EffectiveScopedBase g os B ban
  let cat := realRoutedEffectiveCatalogue (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let next := realRoutedEffectiveNext (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let key := realRoutedEffectiveKey (Root:=Root) (g:=g) (os:=os) (B:=B) ban
  let full := logicalMarkerOf (Root:=Root) (g:=g) (os:=os) (B:=B) seed ban
  let badF : Set (O→ℝ) := {x | ∃ j : Fin 3,∃ sx : Address Root g os B→Bool,
    RawReach (fun a=>x (full a,sx a)) catalog nextCall q (r j) (t j)}
  let badR : Set (O→ℝ) := {x | ∃ j : Fin 3,∃ sx : U→Bool,
    RawReach (fun a=>x (key a,sx (key a))) cat next q (.inl (r j)) (t j)}
  let bad := badF∪badR
  let E := namedEffectiveStoppedBraceLoss hinit seed seen ban phys localOrd q r t y
  let F := longNamedRejectedEvent hinit seed seen ban phys localOrd q r t y
  let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
  let num := groupedClockOrdinal raw phys localOrd
  let f (j : Fin 3) := routedBraceScore ban num q (r j) (t j)
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  let : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  have hMassF : μ badF≤((3*(6*row)^q:ℕ):ℝ≥0∞)*(q.factorial:ℝ≥0∞)⁻¹ :=
    actual_full_scoped_common_raw_cutoff seed ban row hw hW r hSup t q
  have hMassR : μ badR≤((3*(6*row)^q:ℕ):ℝ≥0∞)*(q.factorial:ℝ≥0∞)⁻¹ :=
    actual_routed_effective_common_raw_cutoff ban row hw hV hW hX (fun j=>.inl (r j)) hSup t q
  have hMass : (μ bad).toReal≤6*(6*(row:ℝ))^q/(q.factorial:ℝ) := by
    have hFin : ((3*(6*row)^q:ℕ):ℝ≥0∞)*(q.factorial:ℝ≥0∞)⁻¹≠⊤ := by
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.factorial_ne_zero q))
    have h := (measure_union_le (μ:=μ) badF badR).trans (add_le_add hMassF hMassR)
    have hx := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hFin,hFin⟩) h
    rw [ENNReal.toReal_add hFin hFin] at hx
    suffices hR : 2*(3*(6*(row:ℝ))^q*(q.factorial:ℝ)⁻¹)=6*(6*(row:ℝ))^q/(q.factorial:ℝ) by
      rw [←hR]
      simpa [ENNReal.toReal_mul,ENNReal.toReal_inv,←two_mul] using hx
    rw [div_eq_mul_inv]
    ring
  have hCell : (μ E).toReal≤(μ F).toReal+(μ bad).toReal := by
    have hBox : ∀ᵐ x ∂μ, Function.Injective x ∧ ∀ j,x j∈Icc (0:ℝ) 1 := by
      filter_upwards [PriorityClockLaw.ae_injective (I:=O) clockMeasure,
        iid_clock_coordinates_unit (I:=O)] with x hI h0
      exact ⟨hI,fun j=>⟨(h0 j).1.le,(h0 j).2⟩⟩
    have hAC : ∀ᵐ x ∂μ, x∈E → x∈F∪bad := by
      filter_upwards [hBox] with x hX hE
      obtain ⟨hInj,hUnit⟩ := hX
      by_cases hB : x∈bad
      · exact Or.inr hB
      · left
        let u : U := .inl y
        let Js := sixGroupedPhysicalStages phys (raw u) r t
        let P := actualPresentation Root g os B hinit
        let guard := sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)
        let E₀ := (scopedCatalogueAnswerHistory (logicalEffectiveCatalog ban) seed ban q Js).stopAtMarkerGuard guard []
        let G := (scopedCatalogueAnswerHistory catalog seed ban q Js).stopAtMarkerGuard guard []
        have hRoot (J) (hJ : J∈Js) : (physicalCall J.root).focus⊆seed ∧ J.root.history.back=[] := by
          obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hJ
          exact ⟨hFocus _,hStart _⟩
        have hSame : G.run x=E₀.run x := actual_scoped_answer_geometry_and_effective_stop_are_identical
          hinit seed seen ban q Js (fun J hJ=>(hRoot J hJ).1) (fun J hJ=>(hRoot J hJ).2)
          hCanon hAll hBan x
        have hRej : ∃ mark,(G.run x).2=.inr mark := by
          rw [hSame]
          exact hE.1
        refine ⟨hInj,hUnit,hRej,?_,?_,hE.2⟩
        · dsimp only
          intro j hj
          let J := Js.map (fromScopedStage seed ban x)
          have hJ : J[j.val]∈J := List.getElem_mem j.isLt
          obtain ⟨e,he,hEq⟩ := List.mem_map.mp hJ
          obtain ⟨i,hI⟩ := List.mem_ofFn.mp (show e∈List.ofFn _ from he)
          subst e
          have hRaw : RawReach (fun z=>x (full z,
              (physicalSelectorOnOffer phys (raw u) (sixSelectorMode i)) z.2.val))
              catalog nextCall q (r (sixSelectorRoot i)) (t (sixSelectorRoot i)) := by
            have hh : RawReach J[j.val].get catalog nextCall q J[j.val].root J[j.val].cutoff := hj
            rw [←hEq] at hh
            exact hh
          exact hB (Or.inl ⟨sixSelectorRoot i,_,hRaw⟩)
        · intro j sx hR
          exact hB (Or.inr ⟨j,sx,hR⟩)
    exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _,measure_ne_top μ _⟩)
      ((measure_mono_ae hAC).trans (measure_union_le (μ:=μ) _ _))).trans_eq
      (ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _))
  exact hCell.trans (add_le_add_right hMass _)

end
end JSP960.TrueFourCycle
