module

public import TrueFourCycleNonincidentActualPrefixCover
public import TrueFourCycleNonincidentFirstTouch
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer}

theorem timeline_visit_mem_invoked
    (P : Presentation O C g os) (xs : List (Action C O)) (v : PivotVisit) :
    v∈timelineVisits P xs ↔ ∃ c o,Action.invoke c o∈xs ∧ visit P c o=v := by
  constructor
  · intro h
    obtain ⟨⟨c,o⟩,hMem,hEq⟩ := List.mem_map.mp h
    exact ⟨c,o,mem_invocations_iff.mp hMem,hEq⟩
  · rintro ⟨c,o,hMem,rfl⟩
    exact List.mem_map_of_mem (mem_invocations_iff.mpr hMem)

theorem timeline_visits_split_at_registered_prefix
    (P : Presentation O C g os) (xs : List (Action C O)) (a b : List PivotVisit)
    (h : timelineVisits P xs=a++b) :
    ∃ p q,xs=p++q ∧ timelineVisits P p=a ∧ timelineVisits P q=b := by
  have hT (ys : List (Action C O)) :
      timelineVisits P ys=ys.filterMap (fun z=>match z with
        | .read _ _ => none
        | .invoke c o => some (visit P c o)) := by
    induction ys with
    | nil => rfl
    | cons z zs ih => cases z <;> simp [ih]
  rw [hT] at h
  obtain ⟨p,q,hx,hp,hq⟩ := List.filterMap_eq_append_iff.mp h
  exact ⟨p,q,hx,(hT p).trans hp,(hT q).trans hq⟩

/-- The first touch is cut from the actual action chronology. For a
one-arm word-only replay all the hypotheses are deterministic properties
of the realized physical word. -/
theorem nonincident_linked_actions_pay_actual_support
    (P : Presentation O C g os) (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (seed : Finset Edge) (seen : Finset ℕ) (xs : List (Action C O))
    (h : Chronology P seen xs) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : seed⊆within seen g.toFinset) (base : Offer) (y : ℕ)
    (hy : y∈seen) (hBase : faceVerts base⊆seen) (hAway : y∉faceVerts base)
    (hLinks : forwardOrdinaryLinks base ((timelineVisits P xs).map PivotVisit.face))
    (hBan : ∀ T∈(timelineVisits P xs).map PivotVisit.face,¬faceVerts T⊆seen)
    (hReach : ∃ T∈(timelineVisits P xs).map PivotVisit.face,y∈faceVerts T) :
    ∃ F : Finset Edge,seed⊆F ∧ F⊆g.toFinset ∧
      F.card=seed.card+2*(firstIntroductions seen (timelineVisits P xs)).length+1 := by
  let V := timelineVisits P xs
  let W := V.map PivotVisit.face
  have hPool (T : Offer) (hT : T∈W) : T∈os := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hT
    obtain ⟨c,o,hin,hvEq⟩ := (timeline_visit_mem_invoked P xs v).mp hv
    obtain ⟨a,b,hSplit⟩ := List.append_of_mem hin
    have hc := ((hSplit ▸ h : Chronology P seen (a++Action.invoke c o::b)).at_invoke P).1
    rw [←hvEq,(visit_spec P hc).1]
    exact (P.sound c o hc).1
  obtain ⟨pre,T,post,prev,x,hW,hPrev,hClean,_hyT,hx,hxPrev,hCross⟩ :=
    first_nonincident_touch_has_cross_edge seen y hy base W hAway hLinks hBan
      (fun U hu e he=>hCanon e (hHost U (hPool U hu) he)) hReach
  obtain ⟨a,b,hV,ha,hb⟩ := List.map_eq_append_iff.mp hW
  obtain ⟨ps,qs,hXs,hPs,_hQs⟩ := timeline_visits_split_at_registered_prefix P xs a b hV
  have hPrevM : prev∈pre := by
    rcases List.mem_cons.mp hPrev with rfl|hp
    · exact False.elim (hx (hBase hxPrev))
    · exact hp
  rw [←ha] at hPrevM
  obtain ⟨u,hU,rfl⟩ := List.mem_map.mp hPrevM
  have hUP : u∈timelineVisits P ps := hPs.symm ▸ hU
  obtain ⟨c,o,hMem,hEq⟩ := (timeline_visit_mem_invoked P ps u).mp hUP
  have hH : Chronology P seen (ps++qs) := hXs ▸ h
  have hc : o∈P.catalog c := by
    obtain ⟨a,b,hSplit⟩ := List.append_of_mem hMem
    have hh : Chronology P seen (a++Action.invoke c o::b) := hSplit ▸ hH.prefix P
    exact (hh.at_invoke P).1
  have hPrevX : x∈faceVerts (P.kind o) := by
    rw [←(visit_spec P hc).1,hEq]
    exact hxPrev
  have hBefore (c : C) (o : O) (ho : Action.invoke c o∈ps) : y∉faceVerts (P.kind o) := by
    obtain ⟨a,b,hSplit⟩ := List.append_of_mem ho
    have hh : Chronology P seen (a++Action.invoke c o::b) := hSplit ▸ hH.prefix P
    have hv : visit P c o∈timelineVisits P ps :=
      (timeline_visit_mem_invoked P ps _).mpr ⟨c,o,ho,rfl⟩
    rw [hPs] at hv
    have hf : (visit P c o).face∈pre := by rw [←ha]; exact List.mem_map_of_mem hv
    simpa only [(visit_spec P (hh.at_invoke P).1).1] using hClean _ hf
  have hT : T∈W := by rw [hW]; exact List.mem_append_right _ List.mem_cons_self
  rw [hXs]
  exact nonincident_first_hit_actual_support P hHost hH hCanon hSeed x y hy hx
    ⟨c,o,hMem,hPrevX⟩ hBefore ⟨T,hPool T hT,hCross⟩

end
end JSP960.TrueFourCycle
