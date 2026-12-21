module

public import TrueFourCycleNativeLateOldNamedChronology
public import TrueFourCycleNativeLateActualNamedPortfolio
@[expose] public section

/-! A genuine paid named call, in its own original old phase,
has the literal cone time order. Staying in the seed is proved
from the globally clean ordinary births, not assumed for the
chosen assay nor inferred from a bounding private replay. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B L : ℕ}

set_option maxHeartbeats 3100000 in
theorem local_named_invocation_stays_on_the_actual_preplanted_core
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (roots : Set (Call Root g os B))
    (r : Call Root g os B) (old part : CatalogTape Root g os B)
    (hSub : part⊆old)
    (hChron : Chronology (actualPresentation Root g os B hinit) seen old)
    (hCa : Causal nextCall (roots,∅) old) (hLocal : Causal nextCall ({r},∅) part)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hRoot : ∀ c∈roots,(physicalCall c).focus⊆seed)
    (hClean : extraSnapshot (actualPresentation Root g os B hinit) seed seen old=∅)
    (c : Call Root g os B) (o : Address Root g os B) (hO : Action.invoke c o∈part)
    (hNamed : faceEdges o.2.val⊆seed) :
    NamedPrefixReach (actualPresentation Root g os B hinit) seed {r} part c := by
  classical
  let P := actualPresentation Root g os B hinit
  let hHost (T : Offer) (hT : T∈os) : faceEdges T⊆g.toFinset :=
    fun e he=>List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) e (mem_faceEdges.mp he))
  let Good (d : Call Root g os B) :=
    NamedPrefixReach P seed {r} part d ∨ ∀ e∈(physicalCall d).focus,e∉seed
  have hStart : ReadyGood Good (({r},∅) : Set (Call Root g os B)×
      Set (Call Root g os B×Address Root g os B)) := ⟨fun d hd=>Or.inl (.root hd),by simp⟩
  have hStep (d : Call Root g os B) (a : Address Root g os B)
      (ha : Action.invoke d a∈part) (hd : Good d) : Good (nextCall a) := by
    have hm := hSub ha
    have hC := (hChron.invoked_face_known P hm).1
    by_cases hN : faceEdges a.2.val⊆seed
    · rcases hd with hNamed'|hOutside
      · exact Or.inl (.next hNamed' ha hN)
      · obtain ⟨f,hf,hE⟩ := (P.sound d a hC).2.2
        exact (hOutside f hf (hN (mem_faceEdges.mpr hE))).elim
    · let hs : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
      let L := hChron.birthLog P hHost hCanon hs
      obtain ⟨j,_,_,hF⟩ := clean_noncore_invocation_has_birth_step P hHost hChron hCa hCanon hAll
        hRoot os.toFinset (fun _=>List.mem_toFinset.mpr) hClean d a hm hN
      change (physicalCall (nextCall a)).focus={L.bornEdge j false,L.bornEdge j true} at hF
      refine Or.inr (fun f hf=>?_ )
      rw [hF] at hf
      simp only [Finset.mem_insert,Finset.mem_singleton] at hf
      rcases hf with rfl|rfl
      · exact L.bornEdge_not_seed j false
      · exact L.bornEdge_not_seed j true
  have hRead := invoke_member_keeps_caller_read hLocal hO
  rcases (hLocal.good_callers hStart hStep).1 c o hRead with hA|hA
  · exact hA
  · obtain ⟨f,hf,hE⟩ := (P.sound c o (hChron.invoked_face_known P (hSub hO)).1).2.2
    exact (hA f hf (hNamed (mem_faceEdges.mpr hE))).elim

set_option maxHeartbeats 3900000 in
theorem paid_named_invocation_dominates_later_clock_in_its_actual_old_phase
    (hinit : ∀ T∈os,Eligible g T)
    (v : ℕ) (vs : Fin (L+1)↪ℕ) (hv : ∀ i,v≠vs i)
    (τ : Fin L→OfferType os) (hτ : ∀ j,faceVerts (τ j).val={v,vs j.castSucc,vs j.succ})
    (seed : Finset Edge) (seen : Finset ℕ) (dir : Bool)
    (r : Call Root g os B) (hr : (physicalCall r).focus={coneSpoke v vs (if dir then 0 else Fin.last L)})
    (hStart : r.history.back=[])
    (part : CatalogTape Root g os B)
    (hPart : Chronology (actualPresentation Root g os B hinit) seen part)
    (hCore : ∀ T∈os,faceEdges T⊆seed → ∃ j,(τ j).val=T)
    (hCap : ∀ c o,Action.invoke c o∈part→c.history.back.length<B)
    (c : Call Root g os B) (o : Address Root g os B) (j : Fin L) (hO : Action.invoke c o∈part)
    (hKind : o.2=τ j)
    (hReach : NamedPrefixReach (actualPresentation Root g os B hinit) seed {r} part c)
    (get : Address Root g os B→ℝ) (prio : OfferType os→ℝ)
    (hGet : ∀ o,(∃ k,τ k=o.2) → get o=prio o.2)
    (D : ℕ) (t : ℝ) (hB : D≤B)
    (hTrace : part⊆(timed get catalog nextCall D r t).1) :
    ∀ i,routedNamedRank dir i<routedNamedRank dir j→prio (τ j)<prio (τ i) := by
  let P := actualPresentation Root g os B hinit
  obtain ⟨p,hPort,hBefore,hNames⟩ := old_named_history_contains_every_earlier_actual_ordinal hinit
    v vs hv τ hτ seed seen dir r hr hStart part hPart hCore hCap c hReach
  have hCat := (hPart.invoked_face_known P hO).1
  have hR := (routed_port_next_named_progress P dir v vs hv _ hτ hPort hCat j
    (congrArg Subtype.val hKind)).1
  have hp : routedConeProgress dir p=routedNamedRank dir j :=
    hR.symm ▸ (routed_named_gate_progress_eq_rank dir j).1
  have hM := actual_named_invocation_has_decreasing_original_named_word (fun T=>∃ k,τ k=T)
    get prio hGet D r t (by simpa [hStart] using hB) (by simp [hStart]) (by simp [hStart])
    c o (hTrace hO) (by
      intro T hT
      rcases List.mem_cons.mp hT with rfl|hT
      · exact ⟨j,hKind.symm⟩
      · exact hNames T hT)
  intro i hi
  rw [hKind] at hM
  exact (List.pairwise_cons.mp hM).1 _ (hBefore i (hp.symm ▸ hi))

end
end JSP960.TrueFourCycle
