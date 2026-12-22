module

public import TrueFourCycleDirectMixedProjection
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.FirstRead JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity MeasureTheory Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P
local instance : Countable Offer :=
  Function.Injective.countable (f:=fun a : Offer => (a.a,a.b,a.c))
    (by intro a b h; cases a; cases b; simp_all)

theorem direct_change_subroster_mass_eq (g : Graph) (on off full : List Offer)
    (hOn : on.toFinset⊆full.toFinset) (hOff : ∀ T∈off,T∈on)
    (hN : on.Nodup) (hNo : off.Nodup) (s : ℝ) (e : Edge) :
    (PriorityClockLaw.clockMeasure clockMeasure)
      (directChangeOnClock g on off (fun x : OfferType full→ℝ=>forwardNamedPrio x) s e) =
    (PriorityClockLaw.clockMeasure clockMeasure)
      (directChangeOnClock g on off (fun x : OfferType on→ℝ=>forwardNamedPrio x) s e) := by
  classical
  let A := directChangeOnClock g on off (fun x : OfferType on→ℝ=>forwardNamedPrio x) s e
  let pr := fun x : OfferType full→ℝ=>x ∘ offerRosterEmbedding hOn
  have hM := clock_marginal_embedding clockMeasure (offerRosterEmbedding hOn)
  have hMeas T : Measurable (fun x : OfferType on→ℝ=>forwardNamedPrio x T) := by
    by_cases hT : T∈on.toFinset
    · simpa [forwardNamedPrio,hT] using (measurable_pi_apply (⟨T,hT⟩:OfferType on))
    · simp [forwardNamedPrio,hT]
  have hA : MeasurableSet A := by
    let C : Set (OfferType on→ℝ) := {x | e∈(scan g (openedOrder on (forwardNamedPrio x) s)).1}
    let D : Set (OfferType on→ℝ) := {x | e∈(scan g (openedOrder off (forwardNamedPrio x) s)).1}
    have hC : MeasurableSet C := (opened_order_measurable_fibers on _ hMeas s).event (fun L => e ∈ (scan g L).1)
    have hD : MeasurableSet D := (opened_order_measurable_fibers off _ hMeas s).event (fun L => e ∈ (scan g L).1)
    have hh : A=(C\D)∪(D\C) := by
      ext x
      change ((decide (x∈C))≠(decide (x∈D))) ↔ x∈(C\D)∪(D\C)
      by_cases c : x∈C <;> by_cases d : x∈D <;> simp [c,d]
    rw [hh]
    exact (hC.diff hD).union (hD.diff hC)
  calc
    _ = (PriorityClockLaw.clockMeasure clockMeasure) (pr ⁻¹' A) := by
      apply measure_congr
      filter_upwards [opened_order_roster_projection_ae hOn on (fun _ h=>h) hN s,
        opened_order_roster_projection_ae hOn off hOff hNo s] with x h1 h2
      change (physicalEdgeBit g (openedOrder on (forwardNamedPrio x) s) e ≠
          physicalEdgeBit g (openedOrder off (forwardNamedPrio x) s) e) ↔
        (physicalEdgeBit g (openedOrder on (forwardNamedPrio (pr x)) s) e ≠
          physicalEdgeBit g (openedOrder off (forwardNamedPrio (pr x)) s) e)
      rw [h1,h2]
    _ = _ := hM.measure_preimage hA.nullMeasurableSet

theorem native_direct_nuisance_eq_typed_change (n : ℕ) (V : Finset ℕ) (A : Offer)
    (e : Edge) (s : ℝ) (h : PrefixTrace (lowerCommonSteps n)) :
    let g := host (physicalCompleteGraph n) h
    let on := nativeNonincidentMask (suffixCatalog (physicalCompleteOffers n) g) V A
    let off := on.filter fun T=>decide (T≠A)
    nativeDirectNuisanceDiff n V A e s h =
    ((PriorityClockLaw.clockMeasure clockMeasure)
      (directChangeOnClock g on off (fun x : OfferType on→ℝ=>forwardNamedPrio x) s e)).toReal := by
  classical
  intro g on off
  unfold nativeDirectNuisanceDiff
  apply congrArg (fun S : Set (OfferType on → ℝ) =>
    ((PriorityClockLaw.clockMeasure clockMeasure) S).toReal)
  ext x
  let P : Prop := e ∈ (scan g (openedOrder off (forwardNamedPrio x) s)).1
  let Q : Prop := e ∈ (scan g (openedOrder on (forwardNamedPrio x) s)).1
  change ((P ∧ ¬Q) ∨ (Q ∧ ¬P)) ↔ (decide Q ≠ decide P)
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP,hQ]

theorem direct_native_double_erasure_eq_alloff (os : List Offer) (V : Finset ℕ)
    (A B : Offer) (hA : faceVerts A⊆V) (hB : faceVerts B⊆V) :
    (nativeNonincidentDoubleMask os V A B).filter (fun U=>decide (U≠A ∧ U≠B))=
      nativeAllInternalOff os V := by
  classical
  unfold nativeNonincidentDoubleMask nativeAllInternalOff
  rw [List.filter_filter]
  congr 1
  funext U
  by_cases ha : U=A <;> by_cases hb : U=B <;> by_cases hV : faceVerts U⊆V <;> simp_all

/-- Real physical gate means on an actual history, without bookkeeping
hypotheses from the future law. Every RHS nuisance is a literal
one-face discrepancy on its own exact marginal tape. -/
theorem native_direct_mixed_background_budget
    (n : ℕ) (V : Finset ℕ) (h : PrefixTrace (lowerCommonSteps n))
    (A B Z : Offer) (hne : A≠B) (hAv : faceVerts A⊆V) (hBv : faceVerts B⊆V)
    (e f d opp : Edge) (hOA : opp∈A.edges) (hOB : opp∈B.edges)
    (hAf : f∈A.edges) (hBd : d∈B.edges) (hE : Z.edges.toFinset=({e,f,d}:Finset Edge))
    (s : ℝ) (hs : s≤1) (hg : (host (physicalCompleteGraph n) h).Nodup) :
    let g := host (physicalCompleteGraph n) h
    let full := suffixCatalog (physicalCompleteOffers n) g
    let os := nativeNonincidentDoubleMask full V A B
    rawGateMixedMean os.toFinset Z g e 1 s ≤
      nativeDirectOffMixedMass n V (![e,f,d]) s true h+
      (nativeDirectNuisanceDiff n V A e 1 h+nativeDirectNuisanceDiff n V A d s h)+
      (nativeDirectNuisanceDiff n V B e 1 h+nativeDirectNuisanceDiff n V B f s h) := by
  classical
  intro g full os
  let p := fun x : OfferType os→ℝ=>forwardNamedPrio x
  let μ : Measure (OfferType os→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  let : IsFiniteMeasure μ := by dsimp [μ, PriorityClockLaw.clockMeasure]; infer_instance
  have ho : os.Nodup := (Finset.nodup_toList _).filter _
  rw [direct_gate_mixed_mean_on_list os ho Z g e f d s hs hE]
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  have hInj : ∀ᵐ x ∂μ,Set.InjOn (p x) {T | T∈os} := by
    filter_upwards [PriorityClockLaw.ae_injective (I:=OfferType os) clockMeasure] with x hx
    intro T hT U hU he
    have ht := List.mem_toFinset.mpr hT
    have hu := List.mem_toFinset.mpr hU
    simp only [p,forwardNamedPrio,dite_eq_left ht,dite_eq_left hu] at he
    exact congrArg Subtype.val (hx he)
  have H := direct_mixed_physical_measure_budget μ g os p s hs hg ho A B hne opp e f d
    hOA hOB hAf hBd hInj
  let off := nativeDirectOffRoster n V h
  let onA := nativeNonincidentMask full V A
  let onB := nativeNonincidentMask full V B
  have Hoff : os.filter (fun U=>decide (U≠A ∧ U≠B))=off :=
    direct_native_double_erasure_eq_alloff full V A B hAv hBv
  have Han : onA=os.filter fun U=>decide (U≠B) :=
    (native_double_mask_one_face full V A B hne hAv hBv).1
  have Hbn : onB=os.filter fun U=>decide (U≠A) :=
    (native_double_mask_one_face full V A B hne hAv hBv).2
  dsimp only at H
  rw [Hoff,←Han,←Hbn] at H
  have hSubset (r : List Offer) (hr : ∀ u∈r,u∈os) : r.toFinset⊆os.toFinset :=
    fun u hu=>List.mem_toFinset.mpr (hr _ (List.mem_toFinset.mp hu))
  have hOnA : onA.toFinset⊆os.toFinset := hSubset _ (by rw [Han]; exact fun _=>List.mem_of_mem_filter)
  have hOnB : onB.toFinset⊆os.toFinset := hSubset _ (by rw [Hbn]; exact fun _=>List.mem_of_mem_filter)
  have hOff : off.toFinset⊆os.toFinset := hSubset _ (by rw [←Hoff]; exact fun _=>List.mem_of_mem_filter)
  have hOffNo : off.Nodup := by rw [←Hoff]; exact ho.filter _
  have split (U W : Offer) (hn : U≠W) (hUv : faceVerts U⊆V) (hWv : faceVerts W⊆V) :
      (nativeNonincidentMask full V U).filter (fun T=>decide (T≠U))=off := by
    unfold nativeNonincidentMask off nativeDirectOffRoster nativeAllInternalOff
    rw [List.filter_filter]
    congr 1
    funext T
    by_cases hT : T=U <;> by_cases hV : faceVerts T⊆V <;> simp_all
  have ha := split A B hne hAv hBv
  have hb := split B A hne.symm hBv hAv
  have hMaskA : ∀ T∈off,T∈onA := by rw [←ha]; exact fun _=>List.mem_of_mem_filter
  have hMaskB : ∀ T∈off,T∈onB := by rw [←hb]; exact fun _=>List.mem_of_mem_filter
  have hQ (i : Edge) (t : ℝ) :
      (μ (directChangeOnClock g onA off p t i)).toReal=nativeDirectNuisanceDiff n V A i t h := by
    rw [direct_change_subroster_mass_eq g onA off os hOnA hMaskA (by rw [Han]; exact ho.filter _)
      hOffNo t i,native_direct_nuisance_eq_typed_change n V A i t h]
    rw [ha]
  have hW (i : Edge) (t : ℝ) :
      (μ (directChangeOnClock g onB off p t i)).toReal=nativeDirectNuisanceDiff n V B i t h := by
    rw [direct_change_subroster_mass_eq g onB off os hOnB hMaskB (by rw [Hbn]; exact ho.filter _)
      hOffNo t i,native_direct_nuisance_eq_typed_change n V B i t h]
    rw [hb]
  rw [hQ,hQ,hW,hW] at H
  change ((PriorityClockLaw.clockMeasure clockMeasure) (directMixedOnClock g os p s e f d)).toReal≤_
  apply H.trans_eq
  rw [direct_mixed_subroster_mass_eq g off os hOff hOffNo s e f d]
  have hMixed :
      ((PriorityClockLaw.clockMeasure clockMeasure)
        (directMixedOnClock g off (fun x : OfferType off → ℝ => forwardNamedPrio x) s e f d)).toReal =
        nativeDirectOffMixedMass n V (![e,f,d]) s true h := by
    unfold nativeDirectOffMixedMass
    apply congrArg (fun S : Set (OfferType off → ℝ) =>
      ((PriorityClockLaw.clockMeasure clockMeasure) S).toReal)
    ext x
    simp [directMixedOnClock,physicalMixedBit,physicalEdgeBit,Bool.and_assoc,
      Fin.forall_fin_succ,g,off]
  rw [hMixed]

end
end JSP960.TrueFourCycle
