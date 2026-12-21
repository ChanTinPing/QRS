module

public import TrueFourCycleNonincidentIndividualTape
public import TrueFourCycleNonincidentTwoPivotUnion
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookJointSurvival JSP960.BookPrivateCavity
open MeasureTheory Set FirstRead
open scoped Classical
noncomputable section
local instance : Countable Offer :=
  Function.Injective.countable (f:=fun a : Offer => (a.a,a.b,a.c))
    (by intro a b h; cases a; cases b; simp_all)

def offerRosterEmbedding {os full : List Offer} (inc : os.toFinset⊆full.toFinset) :
    OfferType os↪OfferType full :=
  ⟨fun T=>⟨T.val,inc T.property⟩,
    fun _ _ h=>Subtype.ext (congrArg (fun T : OfferType full => T.val) h)⟩

theorem forward_named_prio_restrict_roster {os full : List Offer}
    (inc : os.toFinset⊆full.toFinset) (x : OfferType full→ℝ) (T : Offer) (h : T∈os) :
    forwardNamedPrio (x ∘ offerRosterEmbedding inc) T=forwardNamedPrio x T := by
  have h' := inc (List.mem_toFinset.mpr h)
  simp [forwardNamedPrio,List.mem_toFinset.mpr h,h',offerRosterEmbedding]

theorem opened_order_roster_projection_ae {os full : List Offer}
    (inc : os.toFinset⊆full.toFinset) (roster : List Offer)
    (hR : ∀ T∈roster,T∈os) (hN : roster.Nodup) (s : ℝ) :
    ∀ᵐ x : OfferType full→ℝ ∂PriorityClockLaw.clockMeasure clockMeasure,
      openedOrder roster (forwardNamedPrio x) s =
      openedOrder roster (forwardNamedPrio (x ∘ offerRosterEmbedding inc)) s := by
  classical
  letI : NoAtoms clockMeasure := by unfold clockMeasure; infer_instance
  filter_upwards [PriorityClockLaw.ae_injective (I:=OfferType full) clockMeasure] with x hx
  apply opened_order_equal_of_clocks_equal_on_roster _ _ _ _ hN
  · intro A hA B hB he
    have hA' : A∈full.toFinset := inc (List.mem_toFinset.mpr (hR A hA))
    have hB' : B∈full.toFinset := inc (List.mem_toFinset.mpr (hR B hB))
    simp only [forwardNamedPrio,hA',hB',dif_pos] at he
    exact congrArg Subtype.val (hx he)
  · intro T hT
    exact (forward_named_prio_restrict_roster inc x T (hR T hT)).symm

/-- Restoring unused physical coordinates of a suppressed face costs
exactly zero in either single-pivot section, with the same marginal
independent clock law, not the OFF-last rank penalty. -/
theorem physical_diff_subroster_mass_eq
    {I : Type*} {off : I} {z : Offer} {g : Graph}
    {seed : Finset Edge} {y n : ℕ} (K : NativeNonincidentCase I off z g seed y n)
    (full : List Offer) (inc : K.os.toFinset⊆full.toFinset) (s : ℝ) :
    let R := K.os.filter fun U=>decide (U≠z)
    (PriorityClockLaw.clockMeasure clockMeasure)
      {x : OfferType full→ℝ | differsOn K.e.val
        (scan g (openedOrder R (forwardNamedPrio x) s)).1
        (scan g (openedOrder K.os (forwardNamedPrio x) s)).1}
      =
    (PriorityClockLaw.clockMeasure clockMeasure)
      {x : OfferType K.os→ℝ | K.directPhysicalDiff s x} := by
  classical
  intro R
  let pr := fun x : OfferType full→ℝ=>x ∘ offerRosterEmbedding inc
  have hM := clock_marginal_embedding clockMeasure (offerRosterEmbedding inc)
  calc
    _ = (PriorityClockLaw.clockMeasure clockMeasure) (pr ⁻¹' {x | K.directPhysicalDiff s x}) := by
      apply measure_congr
      filter_upwards [opened_order_roster_projection_ae inc R
        (fun _ h=>List.mem_of_mem_filter h) (K.rosterUnique.filter _) s,
        opened_order_roster_projection_ae inc K.os (fun _ h=>h) K.rosterUnique s]
        with x hx hY
      change differsOn K.e.val (scan g (openedOrder R (forwardNamedPrio x) s)).1
        (scan g (openedOrder K.os (forwardNamedPrio x) s)).1 = K.directPhysicalDiff s (pr x)
      rw [hx,hY]
      rfl
    _ = _ := hM.measure_preimage (native_direct_physical_diff_measurable K s).nullMeasurableSet


set_option maxHeartbeats 1800000 in
/-- For two enabled nonincident faces the unconditional suffix coupling
cost is the sum of the two canonical single-face prices. This theorem is
pointwise in the actual accepted prefix; its averaging is linear. -/
theorem two_physical_nonincident_canonical_prices
    {I : Type*} [Fintype I] {o₁ o₂ : I} {z₁ z₂ : Offer}
    {g : Graph} {seed₁ seed₂ : Finset Edge} {y₁ y₂ n : ℕ}
    (K₁ : NativeNonincidentCase I o₁ z₁ g seed₁ y₁ n)
    (K₂ : NativeNonincidentCase I o₂ z₂ g seed₂ y₂ n)
    (full : List Offer) (hN : full.Nodup)
    (h₁ : K₁.os=full.filter fun T=>decide (T≠z₂))
    (h₂ : K₂.os=full.filter fun T=>decide (T≠z₁))
    (hG : g.Nodup) (hZ : z₁≠z₂) (e opp : Edge)
    (he₁ : K₁.e.val=e) (he₂ : K₂.e.val=e) (hOpp₁ : opp∈z₁.edges) (hOpp₂ : opp∈z₂.edges)
    (s : ℝ) (hs : s≤1) :
    let μ : Measure (OfferType full→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let off := full.filter fun U=>decide (U≠z₁ ∧ U≠z₂)
    let A : Set (OfferType full→ℝ) := {x | e∈(scan g (openedOrder full (forwardNamedPrio x) s)).1}
    let B : Set (OfferType full→ℝ) := {x | e∈(scan g (openedOrder off (forwardNamedPrio x) s)).1}
    |(μ A).toReal-(μ B).toReal| ≤
      ((PriorityClockLaw.clockMeasure clockMeasure)
        {x : ClockWithout o₁→ℝ | nativeCutoffDiscrepant K₁.label K₁.pivot (K₁.localTape x) s K₁.e}).toReal+
      ((PriorityClockLaw.clockMeasure clockMeasure)
        {x : ClockWithout o₂→ℝ | nativeCutoffDiscrepant K₂.label K₂.pivot (K₂.localTape x) s K₂.e}).toReal := by
  classical
  intro μ off A B
  letI : IsFiniteMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  let get : (OfferType full→ℝ)→Offer→ℝ := fun x=>forwardNamedPrio x
  have hGet T : Measurable fun x=>get x T := by
    by_cases hh : T∈full.toFinset
    · simpa [get,forwardNamedPrio,hh] using (measurable_pi_apply (⟨T,hh⟩:OfferType full))
    · simp [get,forwardNamedPrio,hh]
  have hA : MeasurableSet A := (opened_order_measurable_fibers full get hGet s).event
    (fun l=>e∈(scan g l).1)
  have hB : MeasurableSet B := (opened_order_measurable_fibers off get hGet s).event
    (fun l=>e∈(scan g l).1)
  let U : Set (OfferType full→ℝ) := {x | differsOn e
    (scan g (openedOrder (K₁.os.filter fun T=>decide (T≠z₁)) (forwardNamedPrio x) s)).1
    (scan g (openedOrder K₁.os (forwardNamedPrio x) s)).1}
  let V : Set (OfferType full→ℝ) := {x | differsOn e
    (scan g (openedOrder (K₂.os.filter fun T=>decide (T≠z₂)) (forwardNamedPrio x) s)).1
    (scan g (openedOrder K₂.os (forwardNamedPrio x) s)).1}
  have hOff₁ : K₁.os.filter (fun T=>decide (T≠z₁))=off := by
    unfold off
    rw [h₁,List.filter_filter]
    congr 1
    funext U
    simp [Bool.and_comm]
  have hOff₂ : K₂.os.filter (fun T=>decide (T≠z₂))=off := by
    unfold off
    rw [h₂,List.filter_filter]
    congr 1
    funext U
    simp [Bool.and_comm]
  letI : NoAtoms clockMeasure := by unfold clockMeasure; infer_instance
  have hCover : ∀ᵐ x ∂μ, x∈(A\B)∪(B\A) → x∈U∪V := by
    filter_upwards [PriorityClockLaw.ae_injective (I:=OfferType full) clockMeasure] with x hx
    have hx' : Set.InjOn (forwardNamedPrio x) {T | T∈full} := by
      intro a ha b hb he
      simp only [forwardNamedPrio,List.mem_toFinset.mpr ha,List.mem_toFinset.mpr hb,dif_pos] at he
      exact congrArg Subtype.val (hx he)
    intro h
    have h' := nonincident_opened_double_mask_diff_in_union g full hG hN
      (forwardNamedPrio x) s hx' z₁ z₂ hZ e opp hOpp₁ hOpp₂ h
    simp only [mem_union,mem_setOf_eq,U,V,hOff₁,hOff₂]
    rw [h₁, h₂]
    exact h'.imp Or.symm Or.symm
  have hMass : (μ ((A\B)∪(B\A))).toReal≤(μ U).toReal+(μ V).toReal := by
    have hh := measure_mono_ae hCover
    exact (ENNReal.toReal_mono (measure_ne_top _ _) hh).trans
      (nonincident_two_face_outer_cost μ _ U V Subset.rfl)
  have hIncl₁ : K₁.os.toFinset⊆full.toFinset := by
    rw [h₁]
    exact fun T hT=>List.mem_toFinset.mpr (List.mem_of_mem_filter (List.mem_toFinset.mp hT))
  have hIncl₂ : K₂.os.toFinset⊆full.toFinset := by
    rw [h₂]
    exact fun T hT=>List.mem_toFinset.mpr (List.mem_of_mem_filter (List.mem_toFinset.mp hT))
  have hCl₁ := physical_diff_subroster_mass_eq K₁ full hIncl₁ s
  have hCl₂ := physical_diff_subroster_mass_eq K₂ full hIncl₂ s
  have hAE₁ := native_nonincident_ambient_physical_scan_ae K₁ s hs
  have hAE₂ := native_nonincident_ambient_physical_scan_ae K₂ s hs
  rw [←native_nonincident_actual_iid_projection K₁ s] at hCl₁
  rw [←native_nonincident_actual_iid_projection K₂ s] at hCl₂
  have hPrice₁ : μ U = (PriorityClockLaw.clockMeasure clockMeasure)
      {x | nativeCutoffDiscrepant K₁.label K₁.pivot (K₁.localTape x) s K₁.e} := by
    refine Eq.trans (b := (PriorityClockLaw.clockMeasure clockMeasure) {x | K₁.physicalDiff s x}) ?_
      (measure_congr (hAE₁.mono fun _ hx => propext hx.symm))
    simpa only [μ,U,he₁] using hCl₁
  have hPrice₂ : μ V = (PriorityClockLaw.clockMeasure clockMeasure)
      {x | nativeCutoffDiscrepant K₂.label K₂.pivot (K₂.localTape x) s K₂.e} := by
    refine Eq.trans (b := (PriorityClockLaw.clockMeasure clockMeasure) {x | K₂.physicalDiff s x}) ?_
      (measure_congr (hAE₂.mono fun _ hx => propext hx.symm))
    simpa only [μ,V,he₂] using hCl₂
  rw [hPrice₁,hPrice₂] at hMass
  exact (actual_coupled_survival_marginal_change μ A B hA hB).trans hMass

#print axioms two_physical_nonincident_canonical_prices
end
end JSP960.TrueFourCycle
