module

public import RemovalTerminalLawEarlyTrackingArmNext
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators
noncomputable local instance : DecidableEq Offer := Classical.decEq Offer

/-- Counting genuine collision candidates at an anchored role: each
additional tested resource specifies at most one candidate triangle. -/
theorem extension_collision_count (T : Finset Offer) (g : Graph)
    (M : Finset Edge) (r : Edge) :
    ((trackingWedges T g r).filter (fun v =>
      ∃ f∈M, f≠r ∧ f∈v.edges)).card ≤ (M.erase r).card := by
  classical
  let A := (trackingWedges T g r).filter (fun v =>
      ∃ f∈M, f≠r ∧ f∈v.edges)
  have h (v : Offer) (hv : v∈A) :
      ∃ f, f∈M.erase r ∧ f∈v.edges := by
    obtain ⟨_,f,hf,hne,hv⟩ := Finset.mem_filter.mp hv
    exact ⟨f,Finset.mem_erase.mpr ⟨hne,hf⟩,hv⟩
  refine Finset.card_le_card_of_injOn
    (fun v => if hv : v∈A then Classical.choose (h v hv) else r) ?_ ?_
  · intro v hv
    change v∈A at hv
    simp only [dite_eq_left hv]
    exact (Classical.choose_spec (h v hv)).1
  · intro v hv u hu heq
    change v∈A at hv
    change u∈A at hu
    simp only [dite_eq_left hv,dite_eq_left hu] at heq
    let f := Classical.choose (h v hv)
    have hf := Classical.choose_spec (h v hv)
    have hu' := Classical.choose_spec (h u hu)
    have hfr : f≠r := (Finset.mem_erase.mp hf.1).1
    have hrv := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2.2
    have hru := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2.2
    exact offer_eq_of_two_edges (Ne.symm hfr) hrv hf.2 hru (by rw [←heq] at hu'; exact hu'.2)

noncomputable def extendOnRealRole (T : Finset Offer) (g : Graph)
    (M : Finset Edge) (r : Edge) : Finset Offer :=
  (trackingWedges T g r).filter (fun v => ∀ f∈M, f≠r → f∉v.edges)

/-- One marks the attachment edge. All loss from previously tested edges
is bounded linearly in the number of tests, not quadratically. -/
theorem extension_advance_count (T : Finset Offer) (g : Graph)
    (M : Finset Edge) (r : Edge) :
    (extendOnRealRole T g M r).card ≤ (trackingWedges T g r).card ∧
    (trackingWedges T g r).card ≤ (extendOnRealRole T g M r).card+(M.erase r).card := by
  classical
  let A := trackingWedges T g r
  let p (v : Offer) := ∀ f∈M, f≠r → f∉v.edges
  have he : (A.filter (fun v => ¬p v)) = A.filter (fun v => ∃ f∈M,f≠r ∧ f∈v.edges) := by
    ext v
    simp only [Finset.mem_filter,p]
    push Not
    rfl
  have h := Finset.card_filter_add_card_filter_not (s:=A) p
  rw [he] at h
  have hb := extension_collision_count T g M r
  change (A.filter (fun v => ∃ f∈M,f≠r ∧ f∈v.edges)).card ≤ (M.erase r).card at hb
  change (A.filter p).card ≤ A.card ∧ A.card ≤ (A.filter p).card+(M.erase r).card
  exact ⟨Finset.card_le_card (Finset.filter_subset _ _),by omega⟩

/-- When no other tested resource is reused, the appended triangle
adds exactly two tested edges, at every finite ladder depth. -/
theorem extension_advance_twoEdges (T : Finset Offer) (g : Graph)
    (M : Finset Edge) (r : Edge) (hr : r∈M)
    (v : Offer) (hv : v∈extendOnRealRole T g M r) :
    (M∪offerEdges v).card=M.card+2 := by
  classical
  obtain ⟨hv,havoid⟩ := Finset.mem_filter.mp hv
  have hrv := (Finset.mem_filter.mp hv).2.2
  have hi : M∩offerEdges v={r} := by
    ext f
    simp only [Finset.mem_inter,Finset.mem_singleton]
    constructor
    · rintro ⟨hM,hv⟩
      by_contra hne
      exact havoid f hM hne ((mem_offerEdges v f).mp hv)
    · rintro rfl
      exact ⟨hr,(mem_offerEdges v _).mpr hrv⟩
  have h := Finset.card_union_add_card_inter M (offerEdges v)
  rw [hi,Finset.card_singleton,card_offerEdges] at h
  omega

end JSP960.RemovalTerminalLaw
