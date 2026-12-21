module

public import BookJointSurvivalPhysicalZero
public import BookSingleSurvivalJointRankLaw
@[expose] public section

/-! The chronological real-clock law adds no extra randomness to the
uniform finite greedy suffix. Restriction to enabled proposals is a
coordinate projection, including when multiple seeds share a vertex. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.CodegreeMomentAssembly JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.RankPermutation
open JSP960.BookSingleSurvival.JointRankLaw JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.BookPrivateCavity
open FirstRead MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable local instance : DecidableEq Offer := Classical.decEq _

noncomputable def orderedEvent (os : List Offer) (P : List Offer → Prop) :
    Set (OfferType os → ℝ) := by
  classical
  exact PriorityClockLaw.rankingEvent
    (Finset.univ.filter fun r : Fin (Fintype.card (OfferType os)) ≃ OfferType os => P (rankList r))

theorem orderedEvent_measurable (os : List Offer) (P : List Offer → Prop) :
    MeasurableSet (orderedEvent os P) := by
  unfold orderedEvent PriorityClockLaw.rankingEvent
  exact MeasurableSet.iUnion fun _ => PriorityClockLaw.measurable_chamber _

theorem orderedEvent_mem_iff (os : List Offer) (P : List Offer → Prop) (x : OfferType os → ℝ) :
    x ∈ orderedEvent os P ↔
      ∃ r : Fin (Fintype.card (OfferType os)) ≃ OfferType os,
        x ∈ PriorityClockLaw.chamber r ∧ P (rankList r) := by
  classical
  simp only [orderedEvent,PriorityClockLaw.rankingEvent,Set.mem_iUnion, Finset.mem_filter,Finset.mem_univ,
    true_and,Subtype.exists]
  tauto

theorem rankList_strictly_ordered {os : List Offer} {r : Fin (Fintype.card (OfferType os)) ≃ OfferType os}
    {x : OfferType os → ℝ} (hx : x ∈ PriorityClockLaw.chamber r) :
    (rankList r).Pairwise (fun U T => physicalTapeExtend os x U < physicalTapeExtend os x T) := by
  change (List.ofFn (fun i => (r i).val)).Pairwise
    (fun U T => physicalTapeExtend os x U < physicalTapeExtend os x T)

  rw [List.pairwise_ofFn]
  intro i j hij
  simp only [physicalTapeExtend_apply]
  exact (show StrictMono (x ∘ r) from hx) hij

theorem rankList_perm_roster {os : List Offer} (hn : os.Nodup)
    (r : Fin (Fintype.card (OfferType os)) ≃ OfferType os) : (rankList r).Perm os := by
  apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr (Subtype.val_injective.comp r.injective)) hn).mpr
  intro x
  constructor
  · intro h
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp h
    rw [←hi]
    exact List.mem_toFinset.mp (r i).2
  · intro h
    let y : OfferType os := ⟨x,List.mem_toFinset.mpr h⟩
    exact List.mem_ofFn.mpr ⟨r.symm y,by simp [y]⟩

private theorem rank_all {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (e : Fin n ≃ I) :
    (rankOutcomeLaw e).outcomes = Finset.univ := by
  classical
  ext r
  constructor
  · intro _
    exact Finset.mem_univ r
  · intro _
    simp [rankOutcomeLaw]

theorem orderedEvent_mass_eq_uniform_rank (os : List Offer) (P : List Offer → Bool) :
    (offerClock os (orderedEvent os (fun l => P l = true))).toReal =
      prob (rankOutcomeLaw (Fintype.equivFin (OfferType os)).symm)
        (fun r => P (rankList r)) := by
  classical
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  let e := (Fintype.equivFin (OfferType os)).symm
  have h := outcome_prob_eq_clock e clockMeasure (fun r => P (rankList r))
  have hOut := rank_all e
  have hSet : orderedEvent os (fun l => P l = true) =
      PriorityClockLaw.rankingEvent ((rankOutcomeLaw e).outcomes.filter fun r => P (rankList r) = true) := by
    rw [hOut]
    ext x
    rw [orderedEvent_mem_iff]
    simp only [PriorityClockLaw.rankingEvent,Set.mem_iUnion,Finset.mem_filter,Finset.mem_univ,
      true_and,Subtype.exists]
    tauto
  rw [hSet]
  exact h.symm

def restrictedClock (os : List Offer) (keep : Offer → Bool) (x : OfferType os → ℝ) :
    OfferType (os.filter keep) → ℝ := fun e =>
  x ⟨e.val,List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp e.property)).1⟩

private theorem clock_extend_restricted (os : List Offer) (keep : Offer → Bool)
    (x : OfferType os → ℝ) (t : Offer) (ht : t ∈ os.filter keep) :
    physicalTapeExtend (os.filter keep) (restrictedClock os keep x) t = physicalTapeExtend os x t := by
  let z : OfferType (os.filter keep) := ⟨t,List.mem_toFinset.mpr ht⟩
  exact (physicalTapeExtend_apply (os.filter keep) (restrictedClock os keep x) z).trans
    (physicalTapeExtend_apply os x
      ⟨t,List.mem_toFinset.mpr (List.mem_filter.mp ht).1⟩).symm

theorem orderedEvent_pullback_of_filter (os : List Offer) (hn : os.Nodup)
    (keep : Offer → Bool) (P : List Offer → Prop) :
    orderedEvent os (fun l => P (l.filter keep)) ⊆
      restrictedClock os keep ⁻¹' orderedEvent (os.filter keep) P := by
  classical
  intro x hx
  obtain ⟨r,hr,hP⟩ := (orderedEvent_mem_iff os _ x).mp hx
  let z := restrictedClock os keep x
  have hz : Function.Injective z := by
    intro i j h
    exact Subtype.ext (congrArg (fun a : OfferType os => a.val) ((PriorityClockLaw.injective_of_chamber hr) h))
  obtain ⟨s,hs⟩ := PriorityClockLaw.exists_chamber hz
  let q := (rankList r).filter keep
  let t := rankList s
  have hQ : q.Perm (os.filter keep) := (rankList_perm_roster hn r).filter _
  have hT : t.Perm (os.filter keep) := rankList_perm_roster (hn.filter _) s
  have hKey : Set.InjOn (physicalTapeExtend os x) ↑(os.toFinset) := by
    intro a ha b hb hab
    have h : x ⟨a,ha⟩ = x ⟨b,hb⟩ := by
      simpa only [←physicalTapeExtend_apply os x] using hab
    exact congrArg Subtype.val ((PriorityClockLaw.injective_of_chamber hr) h)
  let f := physicalTapeExtend os x
  have hq : q.Pairwise (fun a b => f a < f b) := (rankList_strictly_ordered hr).filter _
  have ht : t.Pairwise (fun a b => f a < f b) :=
    (rankList_strictly_ordered hs).imp_of_mem (fun {a b} ha hb hab => by
      have ha' := hT.mem_iff.mp ha
      have hb' := hT.mem_iff.mp hb
      change physicalTapeExtend (os.filter keep) (restrictedClock os keep x) a <
        physicalTapeExtend (os.filter keep) (restrictedClock os keep x) b at hab
      simpa only [clock_extend_restricted os keep x _ ha',
        clock_extend_restricted os keep x _ hb',f] using hab)
  have hEq : q = t := by
    have hh : (q.map f).Perm (t.map f) := (hQ.trans hT.symm).map f
    have hSorted₁ : (q.map f).Pairwise (· ≤ ·) := List.pairwise_map.mpr (hq.imp le_of_lt)
    have hSorted₂ : (t.map f).Pairwise (· ≤ ·) := List.pairwise_map.mpr (ht.imp le_of_lt)
    have hMapping := List.Perm.eq_of_pairwise' hSorted₁ hSorted₂ hh
    apply List.ext_getElem
    · simpa only [List.length_map] using congrArg List.length hMapping
    · intro i hi hj
      apply hKey (List.mem_toFinset.mpr (List.mem_filter.mp (hQ.mem_iff.mp (List.getElem_mem hi))).1)
        (List.mem_toFinset.mpr (List.mem_filter.mp (hT.mem_iff.mp (List.getElem_mem hj))).1)
      have eq := congrArg (fun l : List ℝ => l[i]?) hMapping
      simp only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at eq
      change some (f q[i]) = some (f t[i]) at eq
      exact Option.some.inj eq
  apply (orderedEvent_mem_iff _ P z).mpr
  refine ⟨s,hs,?_⟩
  change P t
  exact hEq ▸ (show P q from hP)

theorem orderedEvent_restrict_mass_le (os : List Offer) (hn : os.Nodup)
    (keep : Offer → Bool) (P : List Offer → Prop) :
    offerClock os (orderedEvent os (fun l => P (l.filter keep))) ≤
      offerClock (os.filter keep) (orderedEvent (os.filter keep) P) := by
  let incl : OfferType (os.filter keep) ↪ OfferType os :=
    ⟨fun e => ⟨e.val,List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp e.property)).1⟩,
      fun _ _ h => Subtype.ext (congrArg (fun a : OfferType os => a.val) h)⟩
  have hp := (clock_marginal_embedding clockMeasure incl).measure_preimage
    (orderedEvent_measurable (os.filter keep) P).nullMeasurableSet
  apply (measure_mono (orderedEvent_pullback_of_filter os hn keep P)).trans_eq
  exact hp

theorem true_ordered_seed_mass_le_enabled (g : Graph) (hg : g.Nodup) (os : List Offer)
    (hn : os.Nodup) (F : Finset Edge) :
    offerClock os (orderedEvent os (fun w => survives F (scan g w).1)) ≤
      offerClock (os.filter (enabled F))
        (orderedEvent (os.filter (enabled F)) (fun w => survives F (scan g w).1)) := by
  refine (measure_mono ?_).trans (orderedEvent_restrict_mass_le os hn _ _)
  intro x hx
  obtain ⟨r,hr,hS⟩ := (orderedEvent_mem_iff os _ x).mp hx
  have hE := disable_preserves_real_positive F g (rankList r) hg hS
  apply (orderedEvent_mem_iff os _ x).mpr
  exact ⟨r,hr,hE.symm ▸ hS⟩

end JSP960.BookJointSurvival.Timeline

