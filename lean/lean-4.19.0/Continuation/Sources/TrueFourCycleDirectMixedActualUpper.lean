module

public import TrueFourCycleDirectRawGate
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity MeasureTheory Set
open scoped ENNReal
noncomputable section

def directMixedOffEvent (g : Graph) (os : List Offer) (A : Fin 3→HostEdge g)
    (s : ℝ) : Set (OfferType os→ℝ) :=
  {x | ∀ j,(A j).val∈
    (scan g (openedOrder os (forwardNamedPrio x) (if j=0 then 1 else s))).1}

def directMixedOffDirt {g : Graph} {os : List Offer} {L : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (A : Fin 3→HostEdge g) (s : ℝ)
    (seed : Finset Edge) (seen : Finset ℕ) (k : ℕ) : Set (OfferType os→ℝ) :=
  {x | directRawGood k x ∧
    1≤(extraSnapshot (actualPresentation (Fin 3) g os L hinit) seed seen
      (mixedTrace (actualPresentation (Fin 3) g os L hinit) k
        (threePhysicalGateJobs (L:=L) x (A 0) (A 1) (A 2) s))).card}

theorem weighted_mixed_event_three_cover
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (A B C E : Set X) (h : ∀ᵐ x ∂μ, x ∈ A → x ∈ (B∪C)∪E) :
    (μ A).toReal≤(μ B).toReal+(μ C).toReal+(μ E).toReal := by
  have h1 := (measure_mono_ae h).trans (measure_union_le (B∪C) E)
  have h2 := h1.trans (add_le_add_right (measure_union_le B C) _)
  have hbc : μ B+μ C≠⊤ := ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,measure_ne_top _ _⟩
  have he : μ E≠⊤ := measure_ne_top _ _
  have hR := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hbc,he⟩) h2
  rwa [ENNReal.toReal_add hbc he,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hR

/-- Original physical (1,s,s) mixed gate under the all-off mask. No
conditioning on the raw cap, absence of ties, or cleanliness. -/
theorem actual_direct_mixed_off_event_upper
    {g : Graph} {os : List Offer} {L : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (hG : g.Nodup) (hO : os.Nodup)
    (A : Fin 3→HostEdge g) (hA : Function.Injective A)
    (k : ℕ) (hk : k≤L+1) (s D η : ℝ) (hs : s∈Icc (0:ℝ) 1) (hD : 0<D) (hη : 0≤η)
    (seed : Finset Edge) (seen : Finset ℕ)
    (hSeen : ∀ j,coversFocus seen ({(A j).val}:Finset Edge))
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hSeed : seed⊆within seen g.toFinset)
    (hOff : ∀ T∈os,¬faceVerts T⊆seen)
    (hCal : ∀ r : Fin 3,∀ e : HostEdge g,∀ t∈Icc (0:ℝ) 1,
      (callMass (rootCall (os:=os) (L:=L) r {e}) k t).toReal≤(1+η)*benchmark D t) :
    let μ : Measure (OfferType os→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    (μ (directMixedOffEvent g os A s)).toReal≤(1+η)^3*benchmark D 1*weight D s+
      (μ (directMixedOffDirt (L:=L) hinit A s seed seen k)).toReal+
      (μ {x | ¬directRawGood k x}).toReal := by
  classical
  intro μ
  letI : IsFiniteMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  let P := actualPresentation (Fin 3) g os L hinit
  let ext (x : OfferType os→ℝ) := extraSnapshot P seed seen (mixedTrace P k
    (threePhysicalGateJobs (L:=L) x (A 0) (A 1) (A 2) s))
  let cl : Set (OfferType os→ℝ) := {x |
    (∀ j : Fin 3, ((callScan (rootCall (os:=os) (L:=L) j {A j}) k
      (if j=0 then 1 else s)).run (x ∘ Prod.snd)).2=true) ∧ ext x=∅}
  let bad : Set (OfferType os→ℝ) := {x | ¬directRawGood k x}
  let dirty := directMixedOffDirt (L:=L) hinit A s seed seen k
  have hCl := direct_three_clean_window hinit k hk A hA s D η hs hD hη seed seen
    hSeen hCanon hSeed hOff hCal
  have hC : ∀ᵐ x ∂μ, x ∈ directMixedOffEvent g os A s → x ∈ (cl∪dirty)∪bad := by
    filter_upwards [iid_clock_avoid_fixed_time_ae (I:=OfferType os) s,
      iid_clock_avoid_fixed_time_ae (I:=OfferType os) 1] with x hST hOT
    intro hx
    by_cases hGood : directRawGood k x
    · left
      by_cases hZ : ext x=∅
      · left
        refine ⟨?_,hZ⟩
        intro j
        have hClock : ∀ u,x u≠(if j=0 then 1 else s) := by
          by_cases hj : j=0 <;> simp [hj,hOT,hST]
        exact (direct_raw_root_eq_actual_cutoff (L:=L) hinit hG hO x hGood.1 hGood.2.1 k
          j (A j) _ hClock hGood.2.2).mpr (hx j)
      · right
        exact ⟨hGood,(Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hZ))⟩
    · exact Or.inr hGood
  exact (weighted_mixed_event_three_cover μ _ cl dirty bad hC).trans
    (add_le_add_right (add_le_add_right hCl _) _)


/-- Intrinsic all-off singleton dirty is paid by the same stopped mixed
packet using (1,0,0). The repeated logical jobs progressively extend
the trace, and do not approximate distinct-root probabilities. -/
theorem actual_direct_single_off_event_upper
    {g : Graph} {os : List Offer} {L : ℕ} (hinit : ∀ T∈os,Eligible g T)
    (hG : g.Nodup) (hO : os.Nodup)
    (e : HostEdge g) (k : ℕ) (hk : k≤L+1) (D η : ℝ)
    (seed : Finset Edge) (seen : Finset ℕ)
    (hSeen : coversFocus seen ({e.val}:Finset Edge))
    (hCanon : ∀ u∈g.toFinset,u.1<u.2) (hSeed : seed⊆within seen g.toFinset)
    (hOff : ∀ T∈os,¬faceVerts T⊆seen)
    (hCal : (callMass (rootCall (os:=os) (L:=L) (0:Fin 3) {e}) k 1).toReal≤
      (1+η)*benchmark D 1) :
    let μ : Measure (OfferType os→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    (μ {x | e.val∈(scan g (openedOrder os (forwardNamedPrio x) 1)).1}).toReal≤
      (1+η)*benchmark D 1+
      (μ (directMixedOffDirt (L:=L) hinit (fun _=>e) 0 seed seen k)).toReal+
      (μ {x | ¬directRawGood k x}).toReal := by
  classical
  intro μ
  letI : IsFiniteMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  let P := actualPresentation (Fin 3) g os L hinit
  let c := rootCall (os:=os) (L:=L) (0:Fin 3) {e}
  let trace (x : OfferType os→ℝ) := timed (x ∘ Prod.snd) catalog nextCall k c 1
  let cl : Set (OfferType os→ℝ) := {x | (trace x).2=true ∧
    extraSnapshot P seed seen (trace x).1=∅}
  let dirty := directMixedOffDirt (L:=L) hinit (fun _=>e) 0 seed seen k
  let bad : Set (OfferType os→ℝ) := {x | ¬directRawGood k x}
  have hCondition x :
      timedBook (x ∘ Prod.snd) catalog nextCall k 1 [c]=trace x := by
    unfold trace
    rw [timedBook]
    cases timed (x ∘ Prod.snd) catalog nextCall k c 1 with
    | mk a b => cases b <;> simp [timedBook]
  have hCl := actual_all_off_clean_singleton_upper (0:Fin 3) hinit k hk e seen seed
    hSeen hCanon hSeed hOff D η hCal
  have hCl' : (μ cl).toReal≤(1+η)*benchmark D 1 := by
    simp only [cl,← hCondition]
    exact hCl
  have hC : ∀ᵐ x ∂μ, e.val∈(scan g (openedOrder os (forwardNamedPrio x) 1)).1 → x ∈
      (cl∪dirty)∪bad := by
    filter_upwards [iid_clock_avoid_fixed_time_ae (I:=OfferType os) 1] with x hT
    intro hx
    by_cases hGood : directRawGood k x
    · left
      by_cases hZ : extraSnapshot P seed seen (trace x).1=∅
      · left
        refine ⟨?_,hZ⟩
        have h := (direct_raw_root_eq_actual_cutoff (L:=L) hinit hG hO x hGood.1 hGood.2.1 k
          (0:Fin 3) e 1 hT hGood.2.2).mpr hx
        have hT' := congrArg Prod.snd (timed_reads (x ∘ Prod.snd) catalog nextCall k c 1)
        rw [←show (trace x).2=((callScan c k 1).run (x ∘ Prod.snd)).2 from hT'] at h
        exact h
      · right
        have hPos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hZ)
        have hMono := clipping_singleton_extra_into_three_jobs (B:=L) hinit k x e seen seed
          hSeen hCanon hSeed
        exact ⟨hGood,hPos.trans_le hMono⟩
    · exact Or.inr hGood
  exact (weighted_mixed_event_three_cover μ _ cl dirty bad hC).trans
    (add_le_add_right (add_le_add_right hCl' _) _)

#print axioms actual_direct_mixed_off_event_upper
#print axioms actual_direct_single_off_event_upper
end
end JSP960.TrueFourCycle
