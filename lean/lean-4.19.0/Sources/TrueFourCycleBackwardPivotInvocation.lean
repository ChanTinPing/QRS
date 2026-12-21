module

public import TrueFourCycleNativeTerminalPath
@[expose] public section

/-! The pivotal terminal-path tail is also positively entered in
one of the two original scans. Its three vertices therefore already
belong to the backwards enrolment, even when the forward word has
no ordinary letter. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem paired_path_invoked_somewhere
    {O T V : Type*} [LinearOrder V]
    (children : O→List O) (kind : O→T) (pivot : T) (k : ℕ)
    (l r : O→V) (t : V) (roster path : List O)
    (h : PairedPivotPath children kind pivot k l r t roster path) :
    ∀ o∈path,Event.enter o∈(scannerVisits children l k t roster).1 ∨
      Event.enter o∈(scannerVisits children r k t roster).1 := by
  induction k generalizing l r t roster path with
  | zero => exact h.elim
  | succ k ih =>
    cases path with
    | nil => exact h.elim
    | cons a path =>
      obtain ⟨_,_,_,hR,_,_,hEnd⟩ := h
      intro o ho
      rcases List.mem_cons.mp ho with rfl|ho
      · exact Or.inr (hR.subset List.mem_cons_self)
      · rcases hEnd with ⟨_,rfl⟩|⟨_,hClock,hL,hP⟩
        · exact False.elim (List.not_mem_nil ho)
        · rcases ih r l (r a) (children a) path hP o ho with hA|hB
          · exact Or.inr (hR.subset (List.mem_cons_of_mem _ hA))
          · rw [←hClock] at hB
            exact Or.inl (hL.subset (List.mem_cons_of_mem _ hB))

-- A standalone form that does not require the joined pair proof.
theorem native_edge_terminal_tapes_enter_the_pivot
    {g : Graph} {os : List Offer} {d : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (hg : g.Nodup) (ho : os.Nodup)
    (label : Fin d ≃ OfferType os) (i : Fin d) (r : OfferType os×Bool→ℝ)
    (hr : Function.Injective r) (hUnit : ∀ q,r q≤1) (B k : ℕ)
    (hRaw : ∀ b : Bool,¬rawOfferWalkWithin os.toFinset (nativeForwardPriority label i r b) k)
    (e : HostEdge g)
    (he :
      let x := nativeForwardClock label r
      let lab := fun j => (label j).val
      let L := c4PhaseOrder lab (hybrid x d)
      let R := c4PhaseOrder lab (hybrid (pointSwap i x) d)
      (e.val∈(scan g L).1 ∧ e.val∉(scan g R).1) ∨ (e.val∈(scan g R).1 ∧ e.val∉(scan g L).1)) :
    let stamp := fun (_ : Call Unit g os B) (o : Address Unit g os B) => o.2.val
    ∃ b : Bool,(label i).val∈invocationCode stamp ((timed
      (twoRawForwardGetter (label i).val r b) catalog nextCall k (nativeTerminalRoot B e) (2:ℝ)).1) := by
  intro stamp
  let P := actualPresentation Unit g os B hinit
  let get (b : Bool) := nativeForwardPriority label i r b ∘ P.kind
  let c := nativeTerminalRoot (os:=os) B e
  obtain ⟨side,path,hP⟩ := native_terminal_edge_has_alternating_path hinit hg ho label i r hr hUnit B k hRaw e he
  obtain ⟨_,_,_,o,ho,hEnd⟩ := paired_path_drop_pivot_order (P.catalog ∘ P.next) P.kind (label i).val k
    (get side) (get (!side)) (2:ℝ) (P.catalog c) path hP
  have hO : o∈path := hEnd.symm ▸ List.mem_append_right _ List.mem_cons_self
  have hOut := paired_path_invoked_somewhere (P.catalog ∘ P.next) P.kind (label i).val k
    (get side) (get (!side)) (2:ℝ) (P.catalog c) path hP o hO
  have hInc (b : Bool) (h : Event.enter o∈(scannerVisits (P.catalog ∘ P.next) (get b)
      k (2:ℝ) (P.catalog c)).1) :
      (label i).val∈invocationCode stamp (timed (twoRawForwardGetter (label i).val r b)
        catalog nextCall k (nativeTerminalRoot B e) 2).1 := by
    rw [nativeForwardGetter_priority label i r b]
    obtain ⟨a,ha⟩ := timed_has_invoke_of_entered (get b) P.catalog P.next k c (2:ℝ) o h
    exact List.mem_map.mpr ⟨(a,o),mem_invocations_iff.mpr ha,ho⟩
  exact hOut.elim (fun h => ⟨side,hInc side h⟩) (fun h => ⟨!side,hInc (!side) h⟩)

end
end JSP960.TrueFourCycle
