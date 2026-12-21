module

public import BookSingleSurvivalLayoutDegrees
@[expose] public section

/-!
# The layout lists every selected candidate exactly once

The reverse segment enumeration includes every nonempty prefix of
either retained path. The result lets a site's required off-pattern
candidates be formed by deleting exactly its selected children.
-/
namespace JSP960.BookSingleSurvival.LayoutCoverage
open TerminalInvariants RemovalProcess Catalog
open SelectedChildren CompetitionCones PathLayout PreparedWitness PathProjection LayoutDegrees
open scoped List
universe u
noncomputable section

variable {Root : Type u} {g : Graph} {os : List Offer} {L : Nat}

theorem cover_left (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (j : Fin (X.stem++X.left).length) :
    addressAt (rootCall X.r (focus X.r)) (X.stem++X.left) j ∈ Set.range (X.clock focus) := by
  by_cases h : j.1 < X.stem.length
  · let i : Fin X.lenStem := ⟨j.1,h⟩
    refine ⟨.inl (.inl i.rev),?_⟩
    change addressAt (rootCall X.r (focus X.r)) X.stem i.rev.rev = _
    rw [Fin.rev_rev,addressAtAppend _ X.stem X.left i]
    rfl
  · have hj : j.1 < X.stem.length + X.left.length := by simpa only [List.length_append] using j.2
    let i : Fin X.lenLeft := ⟨j.1-X.stem.length,by change _ < X.left.length; omega⟩
    refine ⟨.inl (.inr i.rev),?_⟩
    change addressAt (rootCall X.r (focus X.r)) (X.stem++X.left) (X.leftIndex i.rev) =
      addressAt (rootCall X.r (focus X.r)) (X.stem++X.left) j
    congr 1
    apply Fin.ext
    change X.stem.length + i.rev.rev.1 = j.1
    rw [Fin.rev_rev]
    change X.stem.length + (j.1-X.stem.length) = j.1
    omega

theorem cover_right (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (j : Fin (X.stem++X.right).length) :
    addressAt (rootCall X.s (focus X.s)) (X.stem++X.right) j ∈ Set.range (X.clock focus) := by
  by_cases h : j.1 < X.stem.length
  · have hr : X.r = X.s := by
      by_contra hn
      have h0 : X.stem.length = 0 := by simp [X.hRoots hn]
      omega
    let i : Fin X.lenStem := ⟨j.1,h⟩
    refine ⟨.inl (.inl i.rev),?_⟩
    change addressAt (rootCall X.r (focus X.r)) X.stem i.rev.rev = _
    rw [Fin.rev_rev,hr,addressAtAppend _ X.stem X.right i]
    rfl
  · have hj : j.1 < X.stem.length + X.right.length := by simpa only [List.length_append] using j.2
    let i : Fin X.lenRight := ⟨j.1-X.stem.length,by change _ < X.right.length; omega⟩
    refine ⟨.inr i.rev,?_⟩
    change addressAt (rootCall X.s (focus X.s)) (X.stem++X.right) (X.rightIndex i.rev) =
      addressAt (rootCall X.s (focus X.s)) (X.stem++X.right) j
    congr 1
    apply Fin.ext
    change X.stem.length + i.rev.rev.1 = j.1
    rw [Fin.rev_rev]
    change X.stem.length + (j.1-X.stem.length) = j.1
    omega

theorem selected_address_covered (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (o : Address Root g os L) (hen : Encoded focus o)
    (hSel : selected X.r X.s (X.stem++X.left) (X.stem++X.right) o.1.root (word o)) :
    o ∈ Set.range (X.clock focus) := by
  have hLen : 0 < (word o).length := List.length_pos_iff.mpr hSel.1
  have core (r : Root) (p : List (OfferType os)) (hCap : p.length ≤ L+1)
      (hTag : o.1.root = r) (hPre : word o <+: p) :
      ∃ j : Fin p.length, o = addressAt (rootCall r (focus r)) p j := by
    let j : Fin p.length := ⟨(word o).length-1,by have := hPre.length_le; omega⟩
    have hWord : word o = word (addressAt (rootCall (L:=L) r (focus r)) p j) := by
      rw [addressAt_word _ _ _ hCap]
      have hNum : j.1+1 = (word o).length := by unfold j; simp; omega
      rw [hNum]
      exact List.prefix_iff_eq_take.mp hPre
    have hEnc : Encoded focus (addressAt (rootCall (L:=L) r (focus r)) p j) := by
      rw [Encoded,addressAt_root]
      refine ⟨p.take j.1,?_ ,rfl⟩
      rw [List.length_take]
      have := j.2
      omega
    exact ⟨j,encoded_word_injective focus hen hEnc
      (hTag.trans (by symm; exact addressAt_root (rootCall r (focus r)) p j)) hWord⟩
  rcases hSel.2 with h | h
  · obtain ⟨j,rfl⟩ := core X.r _ X.hLeft h.1 h.2
    exact cover_left X focus j
  · obtain ⟨j,rfl⟩ := core X.s _ X.hRight h.1 h.2
    exact cover_right X focus j

theorem same_call_encoded (focus : Root → Finset (HostEdge g)) (o p : Address Root g os L)
    (hp : Encoded focus p) (he : o.1 = p.1) : Encoded focus o := by
  unfold Encoded at *
  rwa [he]

def selectedAt (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (c : Call Root g os L) : Finset (Address Root g os L) := by
  classical
  exact (childrenOf X focus c).image (X.clock focus)

theorem selectedAt_card (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (c : Call Root g os L) : (selectedAt X focus c).card = (childrenOf X focus c).card := by
  classical
  exact Finset.card_image_of_injective _ (X.clock_injective focus)

theorem mem_selectedAt (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (c : Call Root g os L) (o : Address Root g os L) :
    o ∈ selectedAt X focus c ↔ o.1 = c ∧ o ∈ Set.range (X.clock focus) := by
  classical
  simp only [selectedAt,Finset.mem_image,Set.mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨(childrenOf_spec X focus c i).mp hi,i,rfl⟩
  · rintro ⟨hc,i,rfl⟩
    exact ⟨i,(childrenOf_spec X focus c i).mpr hc,rfl⟩

theorem selectedAt_iff_word (X : Layout Root os L) (focus : Root → Finset (HostEdge g))
    (o : Address Root g os L)
    (h : o.1 ∈ sites X focus) :
    o ∈ selectedAt X focus o.1 ↔
      selected X.r X.s (X.stem++X.left) (X.stem++X.right) o.1.root (word o) := by
  classical
  rw [mem_selectedAt,eq_self,true_and]
  constructor
  · rintro ⟨j,rfl⟩
    exact X.clock_selected focus j
  · intro hSel
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp h
    exact selected_address_covered X focus o
      (same_call_encoded focus o (X.clock focus j) (clock_encoded X focus j) hj.symm) hSel

end
end JSP960.BookSingleSurvival.LayoutCoverage
