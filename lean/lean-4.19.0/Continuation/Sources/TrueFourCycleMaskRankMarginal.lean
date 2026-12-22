module

public import TrueFourCycleNormalizedSectorLedger
public import TrueFourCycleDirectLiteralRank
public import BookJointSurvivalOrderLaw
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.RankPermutation
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.BookPrivateCavity JSP960.CodegreeMomentAssembly MeasureTheory Set
open scoped Classical
noncomputable section

private theorem opened_whole_rank_on_unit_chamber {os : List Offer} (hO : os.Nodup)
    (x : OfferType os→ℝ) (r : Fin (Fintype.card (OfferType os))≃OfferType os)
    (hC : x∈PriorityClockLaw.chamber r) (hU : ∀ u,x u≤1) :
    openedOrder os (physicalTapeExtend os x) 1=rankList r := by
  let p := physicalTapeExtend os x
  have hI : Set.InjOn p {T | T∈os} := by
    intro A hA B hB hAB
    have hh := PriorityClockLaw.injective_of_chamber hC
      (show x ⟨A,List.mem_toFinset.mpr hA⟩=x ⟨B,List.mem_toFinset.mpr hB⟩ from by
        simpa only [←physicalTapeExtend_apply os x] using hAB)
    exact congrArg Subtype.val hh
  have hR := rankList_perm_roster hO r
  have hND : (rankList r).Nodup := hR.nodup_iff.mpr hO
  have hP := (List.perm_ext_iff_of_nodup (openedOrder_nodup hO p 1) hND).mpr (by
    intro T
    rw [mem_openedOrder,hR.mem_iff]
    refine ⟨And.left,fun hT=>⟨hT,?_⟩⟩
    exact by simpa only [p,←physicalTapeExtend_apply os x] using hU ⟨T,List.mem_toFinset.mpr hT⟩)
  let R (a b : Offer) := p a<p b ∨ a=b
  let : Std.Antisymm R := ⟨by
    intro A B h k
    exact h.elim (fun hAB=>k.elim (fun hBA=>(lt_asymm hAB hBA).elim) Eq.symm) id⟩
  refine List.Perm.eq_of_pairwise' (r:=R) ?_ ?_ hP
  · exact (openedOrder_sorted hO p hI 1).imp Or.inl
  · exact (rankList_strictly_ordered hC).imp Or.inl

/-- Finite-rank deletion and the iid physical marginal are exactly the
same for *every* fixed mask on the original suffix roster; no
normalization or conditional loss comes from projecting unused clocks. -/
theorem rawResourceMarginal_eq_rank_filtered (T : Finset Offer) (g : Graph)
    (keep : Offer→Bool) (e : Edge) :
    let os := suffixCatalog T g
    rawResourceMarginal (os.filter keep).toFinset g e 1 =
      mean (suffixLaw T g) (fun r=>bit (decide (e∈(scan g ((rankList r).filter keep)).1))) := by
  classical
  intro os
  let K := os.filter keep
  let μ : Measure (OfferType os→ℝ) := offerClock os
  let P (l : List Offer) := decide (e∈(scan g (l.filter keep)).1)
  let A := orderedEvent os (fun l=>P l=true)
  have hA : MeasurableSet A := orderedEvent_measurable os _
  have hO : os.Nodup := suffixCatalog_nodup T g
  have hK : K.Nodup := hO.filter _
  have hS : K.toFinset⊆os.toFinset :=
    fun _ h=>List.mem_toFinset.mpr (List.mem_of_mem_filter (List.mem_toFinset.mp h))
  rw [raw_marginal_on_ambient os.toFinset K.toFinset hS g e 1]
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  have hEq : ∀ᵐ x ∂μ,
      offSurvival K.toFinset.toList (rosterClock os.toFinset x) g e 1 =
        A.indicator (fun _=>1) x := by
    filter_upwards [PriorityClockLaw.ae_injective (I:=OfferType os) clockMeasure,
      iid_clock_coordinates_unit (I:=OfferType os)] with x hx hU
    obtain ⟨r,hr⟩ := PriorityClockLaw.exists_chamber hx
    let p := physicalTapeExtend os x
    have hClock : rosterClock os.toFinset x=p := rfl
    have hI : Set.InjOn p {U | U∈os} := by
      intro a ha b hb h
      have he : x ⟨a,List.mem_toFinset.mpr ha⟩=x ⟨b,List.mem_toFinset.mpr hb⟩ := by
        simpa only [p,←physicalTapeExtend_apply os x] using h
      exact congrArg Subtype.val (hx he)
    have hI' : Set.InjOn p {U | U∈K.toFinset.toList} :=
      fun a ha b hb h=>hI (List.mem_of_mem_filter (show a∈K by simpa using ha))
        (List.mem_of_mem_filter (show b∈K by simpa using hb)) h
    have hK' : openedOrder K.toFinset.toList p 1=openedOrder K p 1 :=
      direct_opened_order_eq_for_set _ _ _ _ (Finset.nodup_toList _) hK hI' (by intro U; simp)
    have hR := opened_whole_rank_on_unit_chamber hO x r hr (fun u=>(hU u).2)
    have hF : openedOrder K p 1=(rankList r).filter keep :=
      (openedOrder_filter_roster os p 1 keep hO hI).trans (congrArg (List.filter keep) hR)
    have hMem : x∈A ↔ P (rankList r)=true := by
      change x∈orderedEvent os (fun l=>P l=true) ↔ P (rankList r)=true
      rw [orderedEvent_mem_iff]
      constructor
      · rintro ⟨s,hs,hP⟩
        rwa [PriorityClockLaw.chamber_unique hs hr] at hP
      · exact fun h=>⟨r,hr,h⟩
    unfold offSurvival
    rw [hClock,hK',hF]
    by_cases hz : e∈(scan g ((rankList r).filter keep)).1
    · have hh : x∈A := hMem.mpr (by simp [P,hz])
      simp [hz,pind,Set.indicator_of_mem hh]
    · have hh : x∉A := fun hy=>hz (of_decide_eq_true (hMem.mp hy))
      simp [hz,pind,Set.indicator_of_notMem hh]
  refine (integral_congr_ae hEq).trans ?_
  rw [integral_indicator hA]
  simp only [integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul,mul_one]
  exact orderedEvent_mass_eq_uniform_rank os P

end
end JSP960.TrueFourCycle
