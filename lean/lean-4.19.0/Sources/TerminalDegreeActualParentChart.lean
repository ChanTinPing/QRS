module

public import TerminalDegreeActualOldType
public import BookSingleSurvivalLongBin
@[expose] public section

/-!
# A real marked path induces an ordered child-parent chart

The immediate previous birth really is a parent at every subsequent
step. This holds for an arbitrarily old starting boundary, hence also
on the last fixed-size suffix of a long actual path.
-/
namespace JSP960.TerminalDegreeAdaptive
open Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookJointSurvival
open JSP960.BookSingleSurvival Catalog Visits PriorCompetition ScaffoldClosure SeedAndAncestors
noncomputable section
variable {R : Type*} {g : Graph} {os : List Offer} {L : ℕ}
local instance : DecidableEq Offer := Classical.decEq _

theorem degree_next_focus_contains_birth
    (hi : ∀ a∈os,Eligible g a) {o : Address R g os L}
    (ho : o∈catalog o.1) (hr : Regular (physicalCall o.1))
    {z : ℕ} (hz : BornOver o z) :
    ∀ f∈(physicalCall (nextCall o)).focus,f.1=z ∨ f.2=z := by
  classical
  let H := (faceVerts o.2.1).erase z
  have hn : z∉H := by simp [H]
  have hf := degree_next_focus_away hi ho hr hz hn
  have hIn : focusInside (nextCall o) (faceVerts o.2.1) :=
    child_focus_inside (Finset.Subset.refl _)
  intro f he
  have hh := hIn f he
  have hv := hf f he
  rcases hv with h|h
  · exact Or.inl (by by_contra hne; exact h (mem_erase.mpr ⟨hne,hh.1⟩))
  · exact Or.inr (by by_contra hne; exact h (mem_erase.mpr ⟨hne,hh.2⟩))

def degreeParentChart (g : Graph) (known : Finset ℕ) (prev : Option ℕ) :
    List ℕ→List Edge→List Offer→Prop
  | [],[],[]=>True
  | z::zs,e::es,T::Ts=>
    (e.1∈known ∧ e.2∈known ∧ z∉known ∧ e.1≠e.2 ∧
      (∀ y,prev=some y→e.1=y ∨ e.2=y) ∧ faceVerts T={e.1,e.2,z} ∧
      edge z e.1∈g.toFinset ∧ edge z e.2∈g.toFinset) ∧
    degreeParentChart g (insert z known) (some z) zs es Ts
  | _,_,_=>False

def degreeFreshAlong (known : Finset ℕ) : List ℕ→Prop
  | []=>True
  | z::zs=>z∉known ∧ degreeFreshAlong (insert z known) zs

theorem degree_actual_ancestry_parent_chart
    (hi : ∀ T∈os,Eligible g T) (c : Call R g os L) (get : Address R g os L→ℝ)
    (fuel : ℕ) (t : ℝ) (p : List (OfferType os)) (hP : pathConditions get fuel c t p)
    (hR : Regular (physicalCall c)) (known : Finset ℕ) (prev : Option ℕ)
    (hOld : focusInside c known)
    (hPrev : ∀ e∈(physicalCall c).focus,∀ k,prev=some k→e.1=k ∨ e.2=k)
    (born : Address R g os L→ℕ)
    (hZ : ∀ a∈ancestryAddresses c p,BornOver a (born a))
    (hFresh : degreeFreshAlong known ((ancestryAddresses c p).map born)) :
    ∃ es, degreeParentChart g known prev ((ancestryAddresses c p).map born) es (p.map Subtype.val) := by
  classical
  induction p generalizing c fuel t known prev with
  | nil => exact ⟨[],trivial⟩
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
      obtain ⟨es,hs⟩:=ih (nextCall o) fuel (get o) hP.2
        (next_regular hi hR ho) (insert z known) (some z) hIn hP'
        (fun a ha=>hZ a (List.mem_cons_of_mem _ ha)) hFresh.2
      exact ⟨e::es,⟨⟨hA,hB,hzN,hNE,hPrev e heC,hV',
        hAdded e.1 (by simp) hA,hAdded e.2 (by simp) hB⟩,hs⟩⟩

#print axioms degree_next_focus_contains_birth
#print axioms degree_actual_ancestry_parent_chart
end
end JSP960.TerminalDegreeAdaptive
