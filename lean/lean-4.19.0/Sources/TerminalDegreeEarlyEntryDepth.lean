module

public import TerminalDegreeVisitCap
public import TerminalDegreeActualRoleEmbedding
public import BookSingleSurvivalPathLayout
@[expose] public section

/-! A stopped visit proof needs calibrated depths only up through the
entry cap, not all potential leaf levels of the very large full exact
scanner. Every ancestor of the cap-triggering entry is behind it in
the same real visitation trace. -/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition ScaffoldClosure PathLayout DefectPaths
open scoped List
noncomputable section
variable {R V : Type*} [LinearOrder V] {g : Graph} {os : List Offer} {L : ℕ}

theorem degree_ancestry_count_at_entry
    (c : Call R g os L) (fuel : ℕ) (t : V) (get : Address R g os L→V)
    (q : Address R g os L) (pre post : List (Event (Address R g os L)))
    (hs : (canonicalVisits c fuel t get).1=pre++Event.enter q::post)
    (hN : (canonicalVisits c fuel t get).1.Nodup) :
    ∃ p : List (OfferType os),
      p.length≤fuel ∧ p.length≤(degreeTraceEntries (pre++[Event.enter q])).card ∧
      (ancestryAddresses c p).getLast?=some q ∧ pathConditions get fuel c t p := by
  classical
  have hQ : Event.enter q∈(canonicalVisits c fuel t get).1 := by rw [hs]; simp
  obtain ⟨p,_,hDepth,hL,hSub,hP⟩:=actual_path_with_competitor_losses c fuel t get q hQ
  have hB := selected_ancestors_before_last c p pre post q (hs ▸ hN) (hs ▸ hSub) hL
  let T := (ancestryAddresses c p).map some
  have hNT : T.Nodup := by
    have hn := hSub.nodup hN
    rw [ancestry_append_entry] at hn
    exact (List.Nodup.of_map Event.enter hn).map (fun _ _ h=>Option.some.inj h)
  have hCover : T.toFinset⊆degreeTraceEntries (pre++[Event.enter q]) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hx)
    have hk : Event.enter j∈pre++[Event.enter q] := by
      by_cases hn : j=q
      · simp [hn]
      · exact List.mem_append_left _ (hB j hj hn)
    let keep : Event (Address R g os L)→Option (Option (Address R g os L))
      | .enter o=>some (some o)
      | .read _=>none
    have hMem : some j∈(pre++[Event.enter q]).filterMap keep :=
      List.mem_filterMap.mpr ⟨_,hk,rfl⟩
    have hTmp := List.mem_toFinset.mpr hMem
    change some j∈degreeTraceEntries (pre++[Event.enter q])
    convert hTmp using 1
    unfold degreeTraceEntries
    congr 2
    exact Subsingleton.elim _ _
  have hC := card_le_card hCover
  rw [List.toFinset_card_of_nodup hNT,List.length_map,ancestry_length] at hC
  exact ⟨p,hDepth,hC,hL,hP⟩

#print axioms degree_ancestry_count_at_entry
end
end JSP960.TerminalDegreeAdaptive
