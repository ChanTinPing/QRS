module

public import TrueFourCycleDirectAnnealedGlue
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.CodegreeMomentAssembly MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

def nativeDirectOffMixedMass (n : ℕ) (seen : Finset ℕ)
    (E : Fin 3→Edge) (s : ℝ) (isTriple : Bool)
    (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let g := host (physicalCompleteGraph n) h
  let os := nativeDirectOffRoster n seen h
  let μ : Measure (OfferType os→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
  (μ {x | if isTriple then
       ∀ j : Fin 3,E j∈(scan g (openedOrder os (forwardNamedPrio x) (if j=0 then 1 else s))).1
     else E 0∈(scan g (openedOrder os (forwardNamedPrio x) 1)).1}).toReal

set_option maxHeartbeats 1200000 in
/-- One physical finite-roster estimate on the genuine annealed prefix:
both the clean term and the first-extra term remember the exact
observed seed. In the singleton case the displayed clean mass is the
clip threshold itself and can be subtracted on each host. -/
theorem eventually_direct_actual_anneal :
    ∀ᶠ n : ℕ in atTop,∀ (seen : Finset ℕ) (S : Finset Edge)
      (_hSeen : seen.card≤4) (_hS : S⊆tetraNamedSeed seen) (_hPos : 3≤S.card)
      (E : Fin 3→Edge) (_hE : ∀ j,E j∈S) (s : ℝ) (_hs : s∈Icc (0:ℝ) 1)
      (isTriple : Bool) (_hTrip : isTriple=true→Function.Injective E)
      (_hSingle : isTriple=false→(∀ j,E j=E 0) ∧ s=0),
      let D := lowerCommonD n
      let η := 3*(n:ℝ)^(-nativeC4CutA/4)
      let G := physicalCompleteGraph n
      let T := physicalCompleteOffers n
      let H := lowerCommonSteps n
      let δ := (n:ℝ)^(-nativeC4CutA)
      let q := paddedPrefixDensity (nativeTerminalWidth n) H n (lowerCommonM₀ n) δ (lowerCommonEll n)
      let Q := prefixLaw T H G
      let ok := fun h : PrefixTrace H=>decide
        (traceGood (nativeC4Strong n) 0 G h ∧ within seen (host G h).toFinset=S)
      let C := if isTriple then (1+η)^3*benchmark D 1*weight D s else 0
      let M := fun h : PrefixTrace H=>if isTriple then nativeDirectOffMixedMass n seen E s isTriple h
        else max 0 (nativeDirectOffMixedMass n seen E s isTriple h-(1+η)*benchmark D 1)
      (∑ h∈Q.outcomes,Q.weight h*(if ok h then M h else 0)) ≤
        q^S.card*C+directDirtySeries n q D η S.card+(n:ℝ)^(-23:ℝ) := by
  classical
  let δ : ℕ→ℝ := fun n=>(n:ℝ)^(-nativeC4CutA)
  have hδ : ∀ᶠ n in atTop,0≤δ n ∧ δ n≤(n:ℝ)^(-nativeC4CutA) :=
    Filter.Eventually.of_forall fun n=>⟨Real.rpow_nonneg (Nat.cast_nonneg n) _,le_rfl⟩
  filter_upwards [eventually_direct_all_off_calibrated.{0},eventually_canonical_native_C4_handoff,
    eventually_shared_c4_padded_corridor δ native_c4_cut_a_pos hδ,
    eventually_native_c4_base_data,native_terminal_integer_bounds,
    eventually_native_direct_dirty_prefix,eventually_direct_raw_failure_small 23 (by norm_num),
    hδ,eventually_ge_atTop (12:ℕ)] with n hCal hPhys hCorr hBase hNum hDirty hRaw hδn hn
  intro seen S hSeen hS hPos E hE s hs isTriple hTrip hSingle D η G T H Δ q Q ok C M
  let k := nativeTerminalDepth n
  let os := nativeDirectOffRoster n seen
  let dirt (h : PrefixTrace H) :=
    ((PriorityClockLaw.clockMeasure clockMeasure)
      {x : OfferType (os h)→ℝ | ∃ (hi : ∀ U∈os h,Eligible (host G h) U)
        (U : Fin 3→HostEdge (host G h)),(∀ j,(U j).val=E j) ∧
          x∈directMixedOffDirt (L:=k) hi U s S seen k}).toReal
  let raw (h : PrefixTrace H) :=
    ((PriorityClockLaw.clockMeasure clockMeasure)
      {x : OfferType (os h)→ℝ | ¬directRawGood k x}).toReal
  have hn₀ : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hD : 0<D := lt_of_lt_of_le zero_lt_one hNum.1
  have hη : 0≤η := by dsimp [η]; positivity
  have hS6 : S.card≤6 := by
    have hLe := Finset.card_le_card hS
    have h := twice_tetraNamedSeed_card seen
    interval_cases hm : seen.card <;> omega
  obtain ⟨hm₁,_,_⟩ := integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le
    (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hn
  have hm : 0<lowerCommonM₀ n-3*(H:ℝ) := (Real.rpow_pos_of_pos hn₀ _).trans_le hm₁
  have hTrack := shared_c4_induced_tracker_all_caps (nativeTerminalWidth n) T G (nativeC4Base n) hBase hm
  have hCanon : ∀ e∈G.toFinset,e.1<e.2 := fun e he=>
    ((completeInitial_mem n e.1 e.2).mp (List.mem_toFinset.mp he)).1
  obtain ⟨_,_,_,_,_,_,_,hW,_,_⟩ := hNum
  obtain ⟨hSmall,_,_⟩ := hCorr (nativeTerminalWidth n) hW
  have hEnd (h : PrefixTrace H) (hg : traceGood (nativeC4Strong n) 0 G h) :
      NativeTerminalEndpoint n nativeC4CutA T (host G h) := by
    have hF : nativeC4Strong n H (host G h) :=
      by simpa only [zero_add] using native_c4_trace_endpoint (nativeC4Strong n) h hg
    exact (hPhys _ hF.1.1.1 hF.1.2 (native_c4_wheels_restrict hF.1.1.2)).1
  have hOK h : ok h=true ↔ traceGood (nativeC4Strong n) 0 G h ∧
      within seen (host G h).toFinset=S := by simp [ok]
  apply direct_seed_stopped_average Q ok M dirt raw C (q^S.card) _ _
  · have hw : 0≤weight D s := by unfold weight; exact inv_nonneg.mpr (by have := hs.1; positivity)
    have hb := (benchmark_pos hD.le (by norm_num : (0:ℝ)≤1)).le
    have hP : 0≤(1+η)^3*benchmark D 1*weight D s :=
      mul_nonneg (mul_nonneg (pow_nonneg (by positivity) _) hb) hw
    cases isTriple
    · simp [C]
    · simpa [C] using hP
  · have hb := prefix_induced_spread_padded T G (nativeC4Strong n) (nativeTerminalWidth n) H
      hn₀ hm hδn.1 (by unfold lowerCommonEll; positivity) hTrack hCanon hSmall S (by
        unfold nativeTerminalWidth
        omega)
    refine le_trans (prob_mono_on Q _ _ ?_) hb
    intro h _ hh
    obtain ⟨hg,hExact⟩ := (hOK h).mp hh
    have hSub : S⊆(host G h).toFinset := by
      rw [←hExact]
      exact Finset.filter_subset _ _
    simp [bareSeed,hg,hSub]
  · intro h _ hok
    obtain ⟨hg,hExact⟩ := (hOK h).mp hok
    let g := host G h
    have HEnd := hEnd h hg
    obtain ⟨hInit,hCard,hRow,_,hPrice⟩ := hCal g seen hSeen HEnd
    have hc j : E j∈g.toFinset := by
      have hj := hE j
      rw [←hExact] at hj
      exact (Finset.mem_filter.mp hj).1
    let U (j : Fin 3) : HostEdge g := ⟨E j,hc j⟩
    have hN : (os h).Nodup := (suffixCatalog_nodup T g).filter _
    have hCover j : coversFocus seen ({(U j).val}:Finset Edge) := by
      have hR := mem_tetraNamedSeed.mp (hS (hE j))
      intro u hu
      rw [Finset.mem_singleton.mp hu]
      exact ⟨hR.1,hR.2.1⟩
    have hf : ∀ T∈os h,¬faceVerts T⊆seen :=
      fun T ht=>of_decide_eq_true (List.mem_filter.mp ht).2
    let μ : Measure (OfferType (os h)→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    letI : IsFiniteMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
    have hDC : ((μ (directMixedOffDirt (L:=k) hInit U s S seen k)).toReal)≤dirt h :=
      ENNReal.toReal_mono (by unfold PriorityClockLaw.clockMeasure; exact measure_ne_top _ _) (measure_mono (by
        intro x hx
        exact ⟨hInit,U,fun _=>rfl,hx⟩))
    cases hT : isTriple
    · have hSingle := hSingle hT
      have hEq : (fun _ : Fin 3=>U 0)=U := by
        funext j
        apply Subtype.ext
        exact (hSingle.1 j).symm
      have hm := actual_direct_single_off_event_upper (L:=k) hInit HEnd.nodup hN (U 0) k
        (by omega) D η S seen (hCover 0) (fun _ hu=>HEnd.canonical _ (List.mem_toFinset.mp hu))
        (by rw [hExact]) hf (hPrice (Fin 3) 0 (U 0) 1 (by simp))
      rw [hEq,←hSingle.2] at hm
      have H := hm.trans (add_le_add_right (add_le_add_left hDC _) _)
      have hFinal : (μ {x | (U 0).val∈(scan g (openedOrder (os h) (forwardNamedPrio x) 1)).1}).toReal -
          (1+η)*benchmark D 1 ≤ dirt h+raw h := by
        rw [sub_le_iff_le_add',← add_assoc]
        exact H
      have hPos : 0≤dirt h+raw h := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      simpa [nativeDirectOffMixedMass,M,C,hT,μ,raw,U] using (max_le hPos hFinal)
    · have hInj : Function.Injective U := fun a b h=>hTrip hT (congrArg Subtype.val h)
      have hM := actual_direct_mixed_off_event_upper (L:=k) hInit HEnd.nodup hN U hInj k (by omega) s D η
        hs hD hη S seen hCover (fun _ hu=>HEnd.canonical _ (List.mem_toFinset.mp hu))
        (by rw [hExact]) hf (hPrice (Fin 3))
      have H := hM.trans (add_le_add_right (add_le_add_left hDC _) _)
      simpa [nativeDirectOffMixedMass,M,C,hT,directMixedOffEvent,μ,raw,U] using H
  · have hDirtyBound := hDirty seen S hSeen hS hPos E hE s
    refine le_trans ?_ hDirtyBound
    unfold mixedClockMass
    apply Finset.sum_le_sum
    intro h hh
    apply mul_le_mul_of_nonneg_left _ (Q.weight_nonneg h hh)
    by_cases ho : ok h=true
    · obtain ⟨hg,hExact⟩ := (hOK h).mp ho
      simp only [ho,if_true,dirt]
      rw [←direct_single_replica_measure]
      apply ENNReal.toReal_mono (by unfold PriorityClockLaw.clockMeasure; exact measure_ne_top _ _)
      exact measure_mono (fun x hx=>⟨hg,hExact,hx⟩)
    · simp only [Bool.not_eq_true] at ho
      simp only [ho,if_false]
      exact ENNReal.toReal_nonneg
  · refine (Finset.sum_le_sum (f:=fun h=>Q.weight h*(if ok h then raw h else 0))
      (g:=fun h=>Q.weight h*(n:ℝ)^(-23:ℝ)) (fun h hh=>?_)).trans_eq ?_
    · apply mul_le_mul_of_nonneg_left _ (Q.weight_nonneg h hh)
      by_cases ho : ok h=true
      · obtain ⟨hg,_⟩ := (hOK h).mp ho
        have hC := hCal (host G h) seen hSeen (hEnd h hg)
        simpa [ho,raw,k] using hRaw (os h) hC.2.1 hC.2.2.1
      · simp [ho,Real.rpow_nonneg (Nat.cast_nonneg n)]
    · rw [←Finset.sum_mul,Q.total,one_mul]

#print axioms eventually_direct_actual_anneal
end
end JSP960.TrueFourCycle
