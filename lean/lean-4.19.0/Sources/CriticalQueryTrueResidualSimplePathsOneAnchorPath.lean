module

public import CriticalQueryTrueResidualSimplePathsSeedRankZero
public import TerminalDegreeActualParentChart
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition ScaffoldClosure SeedAndAncestors
noncomputable section
variable {R : Type*} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _

theorem path_parent_chart_one_anchor
    (hi : ∀ T∈os,Eligible g T) (c : Call R g os L) (get : Address R g os L→ℝ)
    (fuel : ℕ) (t : ℝ) (p : List (OfferType os)) (hP : pathConditions get fuel c t p)
    (hR : Regular (physicalCall c)) (known : Finset ℕ) (prev : Option ℕ)
    (hOld : focusInside c known)
    (anchors : Finset ℕ) (hAnch : anchors⊆known)
    (hAvoid : ∀ e∈(physicalCall c).focus,¬(e.1∈anchors ∧ e.2∈anchors))
    (hPrev : ∀ e∈(physicalCall c).focus,∀ k,prev=some k→e.1=k ∨ e.2=k)
    (born : Address R g os L→ℕ)
    (hZ : ∀ a∈ancestryAddresses c p,BornOver a (born a))
    (hFresh : degreeFreshAlong known ((ancestryAddresses c p).map born)) :
    ∃ es, degreeParentChart g known prev ((ancestryAddresses c p).map born) es (p.map Subtype.val) ∧ ∀ e∈es,¬(e.1∈anchors ∧ e.2∈anchors) := by
  classical
  induction p generalizing c fuel t known prev with
  | nil => exact ⟨[],trivial,by simp⟩
  | cons T ps ih =>
    cases fuel with
    | zero => exact hP.elim
    | succ fuel =>
      let o : Address R g os L := (c,T)
      have ho : o∈catalog c := hP.1.1
      let z := born o
      have hz : BornOver o z := hZ o List.mem_cons_self
      obtain ⟨a,b,he,hV⟩:=hz
      let e := edge a b
      have heC : e∈(physicalCall c).focus := he
      obtain ⟨hA,hB⟩:=hOld e heC
      have hzN : z∉known := hFresh.1
      have hV' : faceVerts T.1 = {e.1,e.2,z} := by
        rcases le_total a b with hl|hl
        · simpa only [e,edge_of_le hl] using hV
        · rw [show e=edge b a from edge_comm a b,edge_of_le hl,hV,Finset.insert_comm a b]
      have hNE : e.1≠e.2 := by
        intro hEq
        have hh := faceVerts_card T.1
        rw [hV',hEq] at hh
        have hC : ({e.2,e.2,z}:Finset ℕ).card≤2 := by
          exact (card_le_card (show ({e.2,e.2,z}:Finset ℕ)⊆{e.2,z} from by simp)).trans
            ((card_insert_le _ _).trans (by simp))
        omega
      have hT := eligible_iff_edges.mp (hi T.1 (List.mem_toFinset.mp T.2))
      have hAdded (i : ℕ) (hm : i∈({e.1,e.2}:Finset ℕ)) (hIn : i∈known) :
          edge z i∈g.toFinset := by
        apply List.mem_toFinset.mpr
        apply hT
        apply mem_faceEdges.mp
        refine edge_mem_faceEdges_iff.mpr ⟨by simp [hV'],?_,fun heq=>hzN (heq.symm ▸ hIn)⟩
        rw [hV']
        rcases Finset.mem_insert.mp hm with rfl|hm
        · simp
        · exact mem_insert_of_mem (mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hm)))
      have hIn : focusInside (nextCall o) (insert z known) :=
        child_focus_inside (bornOver_inside ⟨a,b,he,hV⟩
          (fun f hf=>⟨mem_insert_of_mem ((hOld f hf).1),mem_insert_of_mem ((hOld f hf).2)⟩)
          (mem_insert_self _ _))
      have hP' : ∀ f∈(physicalCall (nextCall o)).focus,∀ k,some z=some k→f.1=k ∨ f.2=k := by
        intro f hf k hh
        have hk := Option.some.inj hh
        subst k
        exact degree_next_focus_contains_birth hi ho hR ⟨a,b,he,hV⟩ f hf
      have hAvoid' (f : Edge) (hf : f∈(physicalCall (nextCall o)).focus) : ¬(f.1∈anchors ∧ f.2∈anchors) := by
        have hs := hP' f hf z rfl
        rintro ⟨h₁,h₂⟩
        exact hzN (hAnch (hs.elim (fun h=>h ▸ h₁) (fun h=>h ▸ h₂)))
      obtain ⟨es,hs,hTail⟩:=ih (nextCall o) fuel (get o) hP.2
        (next_regular hi hR ho) (insert z known) (some z) hIn
        (fun a ha=>mem_insert_of_mem (hAnch ha)) hAvoid' hP'
        (fun a ha=>hZ a (List.mem_cons_of_mem _ ha)) hFresh.2
      refine ⟨e::es,⟨⟨hA,hB,hzN,hNE,hPrev e heC,hV',
        hAdded e.1 (by simp) hA,hAdded e.2 (by simp) hB⟩,hs⟩,?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl|hf
      · exact hAvoid _ heC
      · exact hTail _ hf
end
end JSP960.TerminalDegreeAdaptive.ManySpines

