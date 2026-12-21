module

public import TrueFourCycleDirectActualGateIntegral
public import TrueFourCycleDirectRimGeometry
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.FirstRead JSP960.BookJointSurvival.Timeline
open MeasureTheory Set
open scoped ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P
local instance : Countable Offer :=
  Function.Injective.countable (f:=fun a : Offer => (a.a,a.b,a.c))
    (by intro a b h; cases a; cases b; simp_all)

private theorem raw_marginal_on_physical_list (g : Graph) (os full : List Offer)
    (hO : os.Nodup) (hS : os.toFinset⊆full.toFinset) (t : ℝ) (e : Edge) :
    rawResourceMarginal os.toFinset g e t =
      ((PriorityClockLaw.clockMeasure clockMeasure)
        {x : OfferType full→ℝ | e∈(scan g (openedOrder os (forwardNamedPrio x) t)).1}).toReal := by
  classical
  let μ : Measure (OfferType full→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  let A : Set (OfferType full→ℝ) :=
    {x | e∈(scan g (openedOrder os (forwardNamedPrio x) t)).1}
  have hB T : Measurable (fun x : OfferType full→ℝ=>forwardNamedPrio x T) := by
    by_cases hT : T∈full.toFinset
    · simpa [forwardNamedPrio,hT] using (measurable_pi_apply (⟨T,hT⟩:OfferType full))
    · simp [forwardNamedPrio,hT]
  have hA : MeasurableSet A := (opened_order_measurable_fibers os _ hB t).event (fun L => e ∈ (scan g L).1)
  rw [raw_marginal_on_ambient full.toFinset os.toFinset hS g e t]
  letI : NoAtoms clockMeasure := by unfold clockMeasure; infer_instance
  have hEq : ∀ᵐ x ∂μ,offSurvival os.toFinset.toList (rosterClock full.toFinset x) g e t =
      A.indicator (fun _=>1) x := by
    filter_upwards [PriorityClockLaw.ae_injective (I:=OfferType full) clockMeasure] with x hx
    have hh : rosterClock full.toFinset x=forwardNamedPrio x := by
      funext U
      by_cases hu : U∈full.toFinset <;> simp [rosterClock,forwardNamedPrio,hu]
    have hi : Set.InjOn (forwardNamedPrio x) {T | T∈os.toFinset.toList} := by
      intro U hu V hv he
      have Hu := hS (Finset.mem_toList.mp hu)
      have Hv := hS (Finset.mem_toList.mp hv)
      simp only [forwardNamedPrio,dif_pos Hu,dif_pos Hv] at he
      exact congrArg Subtype.val (hx he)
    have hs := direct_opened_order_eq_for_set os.toFinset.toList os _ t
      (Finset.nodup_toList _) hO hi (by intro u; simp)
    unfold offSurvival
    rw [hh,hs]
    by_cases h : x∈A
    · have h' : e∈(scan g (openedOrder os (forwardNamedPrio x) t)).1 := h
      simp [Set.indicator_of_mem h,pind,h']
    · have h' : e∉(scan g (openedOrder os (forwardNamedPrio x) t)).1 := h
      simp [Set.indicator_of_not_mem h,pind,h']
  rw [integral_congr_ae hEq,integral_indicator hA]
  simp [Measure.real,μ,A]

theorem native_direct_off_singleton_is_carrier (n : ℕ) (V : Finset ℕ)
    (h : PrefixTrace (lowerCommonSteps n)) (E : Fin 3→Edge) :
    let g := host (physicalCompleteGraph n) h
    rawResourceMarginal (nativeDirectOffRoster n V h).toFinset g (E 0) 1 =
      nativeDirectOffMixedMass n V E 0 false h := by
  intro g
  let os := nativeDirectOffRoster n V h
  have hN : os.Nodup := (Finset.nodup_toList _).filter _
  rw [raw_marginal_on_physical_list g os os hN Finset.Subset.rfl 1 (E 0)]
  rfl

/-- Remaining nonincident proxy versus truly all-off. Each discrepancy
uses one canonical physical tape, even when the unchosen second face
is an actually enabled triangle in the ambient suffix. -/
theorem native_direct_proxy_difference_budget (n : ℕ) (V : Finset ℕ)
    (h : PrefixTrace (lowerCommonSteps n)) (A B : Offer)
    (hne : A≠B) (hAv : faceVerts A⊆V) (hBv : faceVerts B⊆V)
    (opp e : Edge) (hOA : opp∈A.edges) (hOB : opp∈B.edges)
    (s : ℝ) (hg : (host (physicalCompleteGraph n) h).Nodup) :
    let g := host (physicalCompleteGraph n) h
    let full := suffixCatalog (physicalCompleteOffers n) g
    let os := nativeNonincidentDoubleMask full V A B
    |rawResourceMarginal os.toFinset g e s-
      rawResourceMarginal (nativeDirectOffRoster n V h).toFinset g e s|≤
      nativeDirectNuisanceDiff n V A e s h+nativeDirectNuisanceDiff n V B e s h := by
  classical
  intro g full os
  let off := nativeDirectOffRoster n V h
  let onA := nativeNonincidentMask full V A
  let onB := nativeNonincidentMask full V B
  let μ : Measure (OfferType os→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  letI : IsFiniteMeasure μ := by dsimp [μ, PriorityClockLaw.clockMeasure]; infer_instance
  let p := fun x : OfferType os→ℝ=>forwardNamedPrio x
  have hO : os.Nodup := (Finset.nodup_toList _).filter _
  have hOff : off=os.filter (fun U=>decide (U≠A ∧ U≠B)) :=
    (direct_native_double_erasure_eq_alloff full V A B hAv hBv).symm
  have hA : onA=os.filter fun U=>decide (U≠B) := (native_double_mask_one_face full V A B hne hAv hBv).1
  have hB : onB=os.filter fun U=>decide (U≠A) := (native_double_mask_one_face full V A B hne hAv hBv).2
  have hOffA : off=onA.filter (fun U=>decide (U≠A)) := by
    rw [hOff,hA,List.filter_filter]
    congr 1; funext U
    by_cases ha : U=A <;> by_cases hb : U=B <;> simp [ha,hb]
  have hOffB : off=onB.filter (fun U=>decide (U≠B)) := by
    rw [hOff,hB,List.filter_filter]
    congr 1; funext U
    by_cases ha : U=A <;> by_cases hb : U=B <;> simp [ha,hb]
  have hNo : off.Nodup := by rw [hOff]; exact hO.filter _
  have hSub (l : List Offer) (hl : ∀ U∈l,U∈os) : l.toFinset⊆os.toFinset :=
    fun _ hu=>List.mem_toFinset.mpr (hl _ (List.mem_toFinset.mp hu))
  have hOs := hSub off (by rw [hOff]; exact fun _=>List.mem_of_mem_filter)
  rw [raw_marginal_on_physical_list g os os hO Finset.Subset.rfl s e,
    raw_marginal_on_physical_list g off os hNo hOs s e]
  let C : Set (OfferType os→ℝ) := {x | e∈(scan g (openedOrder os (p x) s)).1}
  let E : Set (OfferType os→ℝ) := {x | e∈(scan g (openedOrder off (p x) s)).1}
  have hp T : Measurable (fun x=>p x T) := by
    by_cases ht : T∈os.toFinset
    · simpa [p,forwardNamedPrio,ht] using (measurable_pi_apply (⟨T,ht⟩:OfferType os))
    · simp [p,forwardNamedPrio,ht]
  have hMC : MeasurableSet C := (opened_order_measurable_fibers os p hp s).event (fun L => e ∈ (scan g L).1)
  have hME : MeasurableSet E := (opened_order_measurable_fibers off p hp s).event (fun L => e ∈ (scan g L).1)
  have hh := actual_coupled_survival_marginal_change μ C E hMC hME
  let U : Set (OfferType os→ℝ) := directChangeOnClock g onA off p s e
  let W : Set (OfferType os→ℝ) := directChangeOnClock g onB off p s e
  letI : NoAtoms clockMeasure := by unfold clockMeasure; infer_instance
  have hAE : (((C\E)∪(E\C)) : Set (OfferType os→ℝ)) ≤ᵐ[μ]
      ((U∪W) : Set (OfferType os→ℝ)) := by
    filter_upwards [PriorityClockLaw.ae_injective (I:=OfferType os) clockMeasure] with x hx
    intro he
    have hI : Set.InjOn (p x) {T | T∈os} := by
      intro T hT U hU h
      have ht := List.mem_toFinset.mpr hT
      have hu := List.mem_toFinset.mpr hU
      simp only [p,forwardNamedPrio,dif_pos ht,dif_pos hu] at h
      exact congrArg Subtype.val (hx h)
    have hD : differsOn e (scan g (openedOrder os (p x) s)).1
        (scan g (openedOrder off (p x) s)).1 := he
    rw [hOff] at hD
    have hY := nonincident_opened_double_mask_diff_in_union g os hg hO (p x) s hI
      A B hne e opp hOA hOB hD
    change differsOn e (scan g (openedOrder (os.filter fun T=>decide (T≠B)) (p x) s)).1
      (scan g (openedOrder (os.filter fun T=>decide (T≠A ∧ T≠B)) (p x) s)).1 ∨ _ at hY
    rw [←hA,←hB,←hOff] at hY
    change x∈U∨x∈W
    have hImp (ls : List Offer) (hD : differsOn e (scan g (openedOrder ls (p x) s)).1
        (scan g (openedOrder off (p x) s)).1) :
        x∈directChangeOnClock g ls off p s e := by
      rcases hD with h|h <;> simp [directChangeOnClock,physicalEdgeBit,h.1,h.2]
    exact hY.imp (hImp onA) (hImp onB)
  have hU : (μ U).toReal=nativeDirectNuisanceDiff n V A e s h := by
    change ((PriorityClockLaw.clockMeasure clockMeasure) (directChangeOnClock g onA off p s e)).toReal=_
    rw [direct_change_subroster_mass_eq g onA off os
      (hSub _ (by rw [hA]; exact fun _=>List.mem_of_mem_filter))
      (by rw [hOffA]; exact fun _=>List.mem_of_mem_filter)
      (by rw [hA]; exact hO.filter _) hNo s e,native_direct_nuisance_eq_typed_change]
    rw [←hOffA]
  have hW : (μ W).toReal=nativeDirectNuisanceDiff n V B e s h := by
    change ((PriorityClockLaw.clockMeasure clockMeasure) (directChangeOnClock g onB off p s e)).toReal=_
    rw [direct_change_subroster_mass_eq g onB off os
      (hSub _ (by rw [hB]; exact fun _=>List.mem_of_mem_filter))
      (by rw [hOffB]; exact fun _=>List.mem_of_mem_filter)
      (by rw [hB]; exact hO.filter _) hNo s e,native_direct_nuisance_eq_typed_change]
    rw [←hOffB]
  exact hh.trans ((ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hAE)).trans
    ((nonincident_two_face_outer_cost μ (U∪W) U W subset_rfl).trans_eq (by rw [hU,hW])))

end
end JSP960.TrueFourCycle
