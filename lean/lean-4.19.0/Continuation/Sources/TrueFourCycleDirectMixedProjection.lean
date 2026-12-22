module

public import TrueFourCycleDirectMixedPhysicalUnion
public import TrueFourCycleDirectCrossingGeometry
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity MeasureTheory Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance : Countable Offer :=
  Function.Injective.countable (f:=fun a : Offer => (a.a,a.b,a.c))
    (by intro a b h; cases a; cases b; simp_all)

theorem direct_mixed_clock_measurable (g : Graph) (os : List Offer)
    {X : Type*} [MeasurableSpace X] (p : X→Offer→ℝ)
    (hp : ∀ z,Measurable (fun x=>p x z)) (s : ℝ) (e f d : Edge) :
    MeasurableSet (directMixedOnClock g os p s e f d) := by
  have ev (r : ℝ) (u : Edge) :
      MeasurableSet {x : X | u∈(scan g (openedOrder os (p x) r)).1} :=
    (opened_order_measurable_fibers os p hp r).event (fun ls=>u∈(scan g ls).1)
  have HH :
      directMixedOnClock g os p s e f d =
      {x : X | e∈(scan g (openedOrder os (p x) 1)).1} ∩
      ({x : X | f∈(scan g (openedOrder os (p x) s)).1} ∩
       {x : X | d∈(scan g (openedOrder os (p x) s)).1}) := by
    ext x
    simp [directMixedOnClock,physicalMixedBit,physicalEdgeBit,Bool.and_assoc]
  rw [HH]
  exact (ev 1 e).inter ((ev s f).inter (ev s d))

/-- Joint event under a larger physical tape equals its actual smaller
product measure. Both cutoffs use the *same* coordinate reindexing. -/
theorem direct_mixed_subroster_mass_eq (g : Graph) (roster full : List Offer)
    (hR : roster.toFinset⊆full.toFinset) (hN : roster.Nodup) (s : ℝ) (e f d : Edge) :
    (PriorityClockLaw.clockMeasure clockMeasure)
      (directMixedOnClock g roster (fun x : OfferType full→ℝ=>forwardNamedPrio x) s e f d) =
    (PriorityClockLaw.clockMeasure clockMeasure)
      (directMixedOnClock g roster (fun x : OfferType roster→ℝ=>forwardNamedPrio x) s e f d) := by
  classical
  let A := directMixedOnClock g roster
    (fun x : OfferType roster→ℝ=>forwardNamedPrio x) s e f d
  let pr := fun x : OfferType full→ℝ=>x ∘ offerRosterEmbedding hR
  have hM := clock_marginal_embedding clockMeasure (offerRosterEmbedding hR)
  have hA : MeasurableSet A := by
    apply direct_mixed_clock_measurable
    intro z
    by_cases hz : z∈roster.toFinset
    · simpa [forwardNamedPrio,hz] using (measurable_pi_apply (⟨z,hz⟩:OfferType roster))
    · simp [forwardNamedPrio,hz]
  calc
    _ = (PriorityClockLaw.clockMeasure clockMeasure) (pr ⁻¹' A) := by
      apply measure_congr
      filter_upwards [opened_order_roster_projection_ae hR roster (fun _ h=>h) hN 1,
        opened_order_roster_projection_ae hR roster (fun _ h=>h) hN s] with x h1 h2
      change physicalMixedBit g (openedOrder roster (forwardNamedPrio x) 1)
        (openedOrder roster (forwardNamedPrio x) s) e f d = true ↔
          physicalMixedBit g (openedOrder roster (forwardNamedPrio (pr x)) 1)
            (openedOrder roster (forwardNamedPrio (pr x)) s) e f d = true
      rw [h1,h2]
    _ = _ := hM.measure_preimage hA.nullMeasurableSet

/-- Sorting a Finset's canonical list instead of the source list gives
exactly the same mixed event under the typed physical iid tape. -/
theorem direct_gate_mixed_mean_on_list
    (os : List Offer) (hN : os.Nodup) (T : Offer) (g : Graph) (e f d : Edge) (s : ℝ)
    (hs : s≤1) (hE : T.edges.toFinset=({e,f,d}:Finset Edge)) :
    rawGateMixedMean os.toFinset T g e 1 s =
      ((PriorityClockLaw.clockMeasure clockMeasure)
       (directMixedOnClock g os (fun x : OfferType os→ℝ=>forwardNamedPrio x)
         s e f d)).toReal := by
  classical
  rw [direct_mixed_gate_mean_eq_three_physical _ _ _ _ _ _ s hs hE]
  congr 1
  apply measure_congr
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  filter_upwards [PriorityClockLaw.ae_injective (I:=OfferType os) clockMeasure] with x hx
  have hClock : rosterClock os.toFinset x=forwardNamedPrio x := by
    funext u
    by_cases hu : u∈os.toFinset <;> simp [rosterClock,forwardNamedPrio,hu]
  have hi : Set.InjOn (forwardNamedPrio x) {T | T∈os.toFinset.toList} := by
    intro A ha B hb he
    have ha' := Finset.mem_toList.mp ha
    have hb' := Finset.mem_toList.mp hb
    simp only [forwardNamedPrio,dite_eq_left ha',dite_eq_left hb'] at he
    exact congrArg Subtype.val (hx he)
  have hw (r : ℝ) : openedOrder os.toFinset.toList (forwardNamedPrio x) r =
      openedOrder os (forwardNamedPrio x) r :=
    direct_opened_order_eq_for_set _ _ _ _ (Finset.nodup_toList _) hN hi (by intro u; simp)
  simp [hClock,hw,directMixedOnClock,physicalMixedBit,physicalEdgeBit,Bool.and_assoc]

end
end JSP960.TrueFourCycle
