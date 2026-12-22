module

public import TrueFourCycleMarginalEquation
public import BookJointSurvivalCombineChecks
public import BookJointSurvivalOrderLaw
public import BookPrivateCavityUnitSupport
@[expose] public section

/-! Draft: actual ON and OFF marginal readout over the unaltered
accepted-prefix suffix rank. All imports are strict recovery modules;
no direct clipping or stochastic masking theorem is required here. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.RankPermutation
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly MeasureTheory Set
open scoped BigOperators Classical
noncomputable section

/-- On a whole-roster unit-box chamber, the physically opened retained
list is exactly the *filtered original* rank list. -/
theorem retained_opened_order_eq_filtered_rank
    {os : List Offer} (hos : os.Nodup) (keep : Offer → Bool)
    (x : OfferType os → ℝ) (r : Fin (Fintype.card (OfferType os)) ≃ OfferType os)
    (hr : x∈PriorityClockLaw.chamber r) (hOne : ∀ u, x u≤1) :
    let K := (os.filter keep).toFinset
    let inc : K↪OfferType os :=
      ⟨fun u=>⟨u.val,List.mem_toFinset.mpr
        (List.mem_filter.mp (List.mem_toFinset.mp u.property)).1⟩,
        fun _a _b h=>Subtype.ext (congrArg (fun u : OfferType os => u.val) h)⟩
    openedOrder K.toList (rosterClock K (x ∘ inc)) 1=(rankList r).filter keep := by
  classical
  intro K inc
  let c := rosterClock K (x ∘ inc)
  let p := physicalTapeExtend os x
  have hIn (u : Offer) (hu : u∈K) : u∈os.toFinset :=
    List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hu)).1
  have hEq (u : Offer) (hu : u∈K) : c u=p u := by
    simp only [c,p,rosterClock,dite_eq_left hu,Function.comp_apply,physicalTapeExtend,dite_eq_left (hIn u hu)]
    rfl
  have hUnit (u : Offer) (hu : u∈K) : c u≤1 := by
    unfold c
    rw [rosterClock,dite_eq_left hu]
    exact hOne _
  have hI : Set.InjOn c {u | u∈K.toList} := by
    intro a ha b hb hab
    have ha' := Finset.mem_toList.mp ha
    have hb' := Finset.mem_toList.mp hb
    have he : x ⟨a,hIn a ha'⟩=x ⟨b,hIn b hb'⟩ := by
      rw [hEq a ha',hEq b hb'] at hab
      simpa only [p,←physicalTapeExtend_apply os x] using hab
    exact congrArg Subtype.val ((PriorityClockLaw.injective_of_chamber hr) he)
  have hR := rankList_perm_roster hos r
  have hn := (hR.nodup_iff.mpr hos).filter keep
  have hMem (u : Offer) : u∈(rankList r).filter keep ↔ u∈K := by
    simp only [K,List.mem_toFinset,List.mem_filter,hR.mem_iff]
  have hPerm := (List.perm_ext_iff_of_nodup
    (openedOrder_nodup (Finset.nodup_toList K) c 1) hn).mpr (by
      intro u
      rw [mem_openedOrder,Finset.mem_toList,hMem]
      exact ⟨And.left,fun hu=>⟨hu,hUnit u hu⟩⟩)
  have hSorted : ((rankList r).filter keep).Pairwise (fun a b=>c a<c b) :=
    ((rankList_strictly_ordered hr).filter keep).imp_of_mem
    (fun {a b} ha hb hab=>by
      change p a<p b at hab
      rw [hEq a ((hMem a).mp ha),hEq b ((hMem b).mp hb)]
      exact hab)
  let : Std.Antisymm (fun a b=>c a<c b) :=
    ⟨fun _ _ h h' => (lt_asymm h h').elim⟩
  exact hPerm.eq_of_pairwise'
    (openedOrder_sorted (Finset.nodup_toList K) c hI 1) hSorted

theorem raw_resource_marginal_original_filtered_rank
    (T : Finset Offer) (g : Graph) (keep : Offer → Bool) (e : Edge) :
    let os := suffixCatalog T g
    rawResourceMarginal (os.filter keep).toFinset g e 1 =
      mean (suffixLaw T g)
        (fun r=>bit (decide (e∈(scan g ((rankList r).filter keep)).1))) := by
  classical
  intro os
  let K := (os.filter keep).toFinset
  let inc : K↪OfferType os :=
    ⟨fun u=>⟨u.val,List.mem_toFinset.mpr
      (List.mem_filter.mp (List.mem_toFinset.mp u.property)).1⟩,
      fun _a _b h=>Subtype.ext (congrArg (fun u : OfferType os => u.val) h)⟩
  let μ := offerClock os
  let f (z : K→ℝ) := offSurvival K.toList (rosterClock K z) g e 1
  let P (l : List Offer) := decide (e∈(scan g (l.filter keep)).1)
  let A := orderedEvent os (fun l=>P l=true)
  have hA : MeasurableSet A := orderedEvent_measurable os _
  have hM := clock_marginal_embedding clockMeasure inc
  have hMf : Measurable f := measurable_offSurvival_array K g e 1
  have hPull : rawResourceMarginal K g e 1 = ∫ x,f (x ∘ inc) ∂μ := by
    unfold rawResourceMarginal
    change (∫ z,f z ∂(PriorityClockLaw.clockMeasure clockMeasure))=_
    rw [←hM.map_eq]
    exact integral_map_of_stronglyMeasurable hM.measurable hMf.stronglyMeasurable
  rw [hPull]
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  have hAE : ∀ᵐ x ∂μ, f (x ∘ inc) = A.indicator (fun _=>1) x := by
    filter_upwards [PriorityClockLaw.ae_injective (I:=OfferType os) clockMeasure,
      iid_clock_coordinates_unit (I:=OfferType os)] with x hx hU
    obtain ⟨r,hr⟩ := PriorityClockLaw.exists_chamber hx
    have hOrder : openedOrder K.toList (rosterClock K (x ∘ inc)) 1=(rankList r).filter keep :=
      retained_opened_order_eq_filtered_rank (suffixCatalog_nodup T g) keep x r hr
        (fun u=>(hU u).2)
    have hMem : x∈A ↔ e∈(scan g ((rankList r).filter keep)).1 := by
      change x∈orderedEvent os (fun l=>P l=true) ↔ _
      rw [orderedEvent_mem_iff]
      constructor
      · rintro ⟨s,hs,hP⟩
        rw [PriorityClockLaw.chamber_unique hs hr] at hP
        exact of_decide_eq_true hP
      · exact fun h=>⟨r,hr,decide_eq_true h⟩
    unfold f offSurvival
    rw [hOrder]
    by_cases h : e∈(scan g ((rankList r).filter keep)).1
    · simp [h,pind,Set.indicator_of_mem (hMem.mpr h)]
    · simp [h,pind,Set.indicator_of_notMem (fun hz=>h (hMem.mp hz))]
  rw [integral_congr_ae hAE,integral_indicator hA]
  simp only [integral_const,Measure.real,smul_eq_mul,mul_one]
  rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
  exact orderedEvent_mass_eq_uniform_rank os P

theorem raw_resource_marginal_original_full_rank
    (T : Finset Offer) (g : Graph) (e : Edge) :
    rawResourceMarginal (suffixCatalog T g).toFinset g e 1 =
      mean (suffixLaw T g) (fun r=>bit (decide (e∈suffixTerminal T g r))) := by
  simpa [List.filter_true,suffixTerminal,terminalGraph,rankList] using
    raw_resource_marginal_original_filtered_rank T g (fun _=>true) e

#print axioms raw_resource_marginal_original_full_rank
#print axioms raw_resource_marginal_original_filtered_rank
end
end JSP960.TrueFourCycle
