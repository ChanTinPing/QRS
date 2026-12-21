module

public import TrueFourCycleIndependentOffNativeMinimalDisjointAncestryAtlas
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- A genuine ancestor above the fork's top has a slot in the
unmodified suffix atlas; it cannot come from the shared trunk. -/
theorem off_native_actual_new_ancestor_suffix_slot
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (s e : Edge) (W : List (Offer×Edge)) (hW : OffShortAtlasArm C s W e)
    (hs₀ : s∈C.graph) (he : e∈C.graph) (q : Offer)
    (hq : q∈degreeGateAncestralBirths C hs e he) (hNew : s.2<q.c) :
    ∃ (j : ℕ) (t : Edge),W[j]?=some (q,t) := by
  rw [off_native_actual_atlas_ancestry_append C hs s e W hW hs₀ he] at hq
  rcases List.mem_append.mp hq with hOld|hLocal
  · exact False.elim ((not_le_of_gt hNew) ((degree_gate_ancestral_top_order C hs s hs₀).1 q hOld))
  · obtain ⟨p,hp,hEq⟩ := List.mem_map.mp hLocal
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hp
    exact ⟨j,p.2,by simpa only [←hEq,Prod.eta] using hj⟩

theorem off_native_atlas_slot_order_of_birth_ages
    (C : DegreeGateCoverChart) (s e : Edge) (W : List (Offer×Edge)) (hW : OffShortAtlasArm C s W e)
    (i j : ℕ) (u v : Offer) (f g : Edge) (hi : W[i]?=some (u,f)) (hj : W[j]?=some (v,g))
    (hAge : u.c<v.c) : i<j := by
  have hSort := off_native_atlas_birth_tops_pairwise C s e W hW
  obtain ⟨hi',hiEq⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj',hjEq⟩ := List.getElem?_eq_some_iff.mp hj
  by_contra! hh
  by_cases he : i=j
  · subst j
    rw [hi] at hj
    cases hj
    exact (lt_irrefl _ hAge)
  · have hJI : j< i := lt_of_le_of_ne hh (Ne.symm he)
    have h := (List.pairwise_iff_getElem.mp hSort) j i hj' hi' hJI
    rw [hiEq,hjEq] at h
    exact (not_lt_of_ge hAge.le) h

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
