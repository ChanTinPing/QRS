module

public import TrueFourCycleNonincidentMaskedScanCoupling
public import TrueFourCycleNonincidentActualCarrier
public import TrueFourCycleNonincidentNativeRawTail
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookJointSurvival
open JSP960.BookJointSurvival.ChronologicalScan MeasureTheory Set
open JSP960.BookPrivateCavity
open scoped Classical
noncomputable section

theorem native_forward_coordinate_value {d : ℕ} {os : List Offer}
    (label : Fin d≃OfferType os) (i : Fin d) (r : OfferType os×Bool→ℝ)
    (u : Offer) (hu : u∈os) (b : Bool) :
    nativeForwardPriority label i r b u =
      r (⟨u,List.mem_toFinset.mpr hu⟩,b && decide (u=(label i).val)) := by
  classical
  unfold nativeForwardPriority
  exact forwardNamedPrio_on_type _ ⟨u,List.mem_toFinset.mpr hu⟩

theorem native_forward_priority_inj_on {d : ℕ} {os : List Offer}
    (label : Fin d≃OfferType os) (i : Fin d) (r : OfferType os×Bool→ℝ)
    (hr : Function.Injective r) (b : Bool) :
    Set.InjOn (nativeForwardPriority label i r b) {u | u∈os} := by
  intro A ha B hb h
  rw [native_forward_coordinate_value label i r A ha b,
    native_forward_coordinate_value label i r B hb b] at h
  exact congrArg (fun x : OfferType os×Bool=>x.1.val) (hr h)

/-- Exact ≤s physical scans and the strict prefix scans in the canonical
fiber use the same lists. The special OFF coordinate is fixed at 1; at
s=1 it is dropped by roster, not incorrectly treated as a generic tie. -/
theorem native_forward_prior_equals_opened_orders {d : ℕ} {os : List Offer}
    (label : Fin d≃OfferType os) (i : Fin d) (r : OfferType os×Bool→ℝ)
    (hN : os.Nodup) (hr : Function.Injective r) (s : ℝ) (hs : s≤1)
    (hOff : r (label i,false)=1)
    (hNoTie : ∀ a,a≠(label i,false) → r a≠s) :
    let lab := fun j=>(label j).val
    let x := nativeForwardClock label r
    let left := nativeForwardPriority label i r false
    let right := nativeForwardPriority label i r true
    ChronologicalScan.prior left s (c4PhaseOrder lab (hybrid x d)) =
      openedOrder (os.filter fun u=>decide (u≠(label i).val)) left s ∧
    ChronologicalScan.prior right s (c4PhaseOrder lab (hybrid (pointSwap i x) d)) =
      openedOrder os right s := by
  intro lab x left right
  obtain ⟨hLP,hRP,hLS,hRS⟩ := nativeForward_sorted_phases label hN i r hr
  have hLi := native_forward_priority_inj_on label i r hr false
  have hRi := native_forward_priority_inj_on label i r hr true
  have hLval : left (label i).val=1 := by
    rw [show left=nativeForwardPriority label i r false from rfl,nativeForwardPriority_key]
    simpa using hOff
  have hLtie : ∀ u∈os,u≠(label i).val→left u≠s := by
    intro u hu hne
    change nativeForwardPriority label i r false u≠s
    rw [native_forward_coordinate_value label i r u hu false]
    exact hNoTie _ (fun E=>hne (congrArg (fun a : OfferType os×Bool=>a.1.val) E))
  have hRtie : ∀ u∈os,right u≠s := by
    intro u hu
    change nativeForwardPriority label i r true u≠s
    rw [native_forward_coordinate_value label i r u hu true]
    apply hNoTie
    intro E
    have he : u=(label i).val := congrArg (fun a : OfferType os×Bool=>a.1.val) E
    have hb := congrArg Prod.snd E
    change (true && decide (u=(label i).val))=false at hb
    simp [he] at hb
  constructor
  · apply strict_prior_eq_physical_masked_order _ _ left left _
      ((hLP.nodup_iff).mpr hN) (hN.filter _) hLS
      (fun _ hu _ hv hj=>hLi (List.mem_of_mem_filter hu) (List.mem_of_mem_filter hv) hj)
      (fun _ _=>rfl)
    intro u
    rw [hLP.mem_iff]
    exact off_last_prior_kept_iff os (label i).val left s hLval hs hLtie u
  · apply strict_prior_eq_physical_masked_order _ _ right right _
      ((hRP.nodup_iff).mpr hN) hN hRS hRi (fun _ _=>rfl)
    intro u
    rw [hRP.mem_iff]
    exact ⟨fun h=>⟨h.1,h.2.le⟩,fun h=>⟨h.1,lt_of_le_of_ne h.2 (hRtie u h.1)⟩⟩

/-- No formal certificate may introduce a different pair of masked worlds:
these are exactly the respective OFF and ON physical greedy scans. -/
theorem native_discrepant_iff_actual_masked_scan {d : ℕ} {os : List Offer}
    {g : Graph} (label : Fin d≃OfferType os) (i : Fin d)
    (r : OfferType os×Bool→ℝ) (hN : os.Nodup) (hr : Function.Injective r)
    (s : ℝ) (hs : s≤1) (hOff : r (label i,false)=1)
    (hNoTie : ∀ a,a≠(label i,false) → r a≠s) (e : HostEdge g) :
    let A := openedOrder (os.filter fun u=>decide (u≠(label i).val))
      (nativeForwardPriority label i r false) s
    let B := openedOrder os (nativeForwardPriority label i r true) s
    nativeCutoffDiscrepant label i r s e ↔
      ((e.val∈(scan g A).1 ∧ e.val∉(scan g B).1) ∨
       (e.val∈(scan g B).1 ∧ e.val∉(scan g A).1)) := by
  intro A B
  obtain ⟨hA,hB⟩ := native_forward_prior_equals_opened_orders label i r hN hr s hs hOff hNoTie
  unfold nativeCutoffDiscrepant
  dsimp only
  rw [hA,hB]


/-- For each fixed integration time, all unpinned raw clocks avoid that
time almost surely; one does not choose a common exceptional set for an
uncountable family of cutoffs. -/
theorem iid_clock_avoid_fixed_time_ae {I : Type*} [Fintype I] (s : ℝ) :
    ∀ᵐ x : I→ℝ ∂PriorityClockLaw.clockMeasure clockMeasure,∀ i,x i≠s := by
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : IsProbabilityMeasure (PriorityClockLaw.clockMeasure clockMeasure : Measure (I→ℝ)) := by
    unfold PriorityClockLaw.clockMeasure
    infer_instance
  let V : Set ℝ := {s}ᶜ
  let U : Set (I→ℝ) := Set.univ.pi (fun _ : I=>V)
  have hV : MeasurableSet V := (measurableSet_singleton s).compl
  have hU : MeasurableSet U := MeasurableSet.pi Set.countable_univ fun _ _=>hV
  have hS : clockMeasure {s}=0 := by
    let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
    exact measure_singleton s
  have hOne : clockMeasure V=1 := by
    dsimp [V]
    rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _),
      measure_univ,hS,tsub_zero]
  have hFull : (PriorityClockLaw.clockMeasure clockMeasure) U=1 := by
    change (Measure.pi (fun _ : I=>clockMeasure)) (Set.univ.pi (fun _ : I=>V))=1
    rw [Measure.pi_pi]
    simp [hOne]
  rw [ae_iff]
  have hSet : {x : I→ℝ | ¬∀ i,x i≠s}=Uᶜ := by
    ext x
    simp [U,V]
  rw [hSet,measure_compl hU (measure_ne_top _ _),measure_univ,hFull,tsub_self]

theorem native_nonincident_ambient_physical_scan_ae
    {I : Type*} [Fintype I] {off : I} {z : Offer} {g : Graph}
    {seed : Finset Edge} {y n : ℕ} (K : NativeNonincidentCase I off z g seed y n)
    (s : ℝ) (hs : s≤1) :
    ∀ᵐ x : ClockWithout off→ℝ ∂PriorityClockLaw.clockMeasure clockMeasure,
      let r := K.localTape x
      let A := openedOrder (K.os.filter fun u=>decide (u≠z))
        (nativeForwardPriority K.label K.pivot r false) s
      let B := openedOrder K.os (nativeForwardPriority K.label K.pivot r true) s
      nativeCutoffDiscrepant K.label K.pivot r s K.e ↔
      ((K.e.val∈(scan g A).1 ∧ K.e.val∉(scan g B).1) ∨
       (K.e.val∈(scan g B).1 ∧ K.e.val∉(scan g A).1)) := by
  classical
  filter_upwards [ae_fill_off_one_injective_unit off,
    iid_clock_avoid_fixed_time_ae (I:=ClockWithout off) s] with x hX hT
  intro r A B
  have hComp (j : OfferType K.os×Bool) : r j=fillOffClock off 1 x (K.embed j) := by
    by_cases hj : j=(K.label K.pivot,false)
    · subst j
      simp [r,NativeNonincidentCase.localTape,fillOffClock,K.offType]
    · have hj' : K.embed j≠off := fun h=>hj (K.embed.injective (h.trans K.offType.symm))
      simp [r,NativeNonincidentCase.localTape,NativeNonincidentCase.localFree,fillOffClock,hj,hj']
  have hr : Function.Injective r := by
    intro a b hab
    apply K.embed.injective
    apply hX.1
    simpa only [hComp a,hComp b] using hab
  have hTie : ∀ j,j≠(K.label K.pivot,false) → r j≠s := by
    intro j hj
    have hj' : K.embed j≠off := fun h=>hj (K.embed.injective (h.trans K.offType.symm))
    simpa [hComp j,fillOffClock,hj'] using hT ⟨K.embed j,hj'⟩
  have hOff : r (K.label K.pivot,false)=1 := by simp [hComp,K.offType,fillOffClock]
  simpa only [K.tag,A,B] using
    native_discrepant_iff_actual_masked_scan K.label K.pivot r K.rosterUnique hr s hs hOff hTie K.e

end
end JSP960.TrueFourCycle
