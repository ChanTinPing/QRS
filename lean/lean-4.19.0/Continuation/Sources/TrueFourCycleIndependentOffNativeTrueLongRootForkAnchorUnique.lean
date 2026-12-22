module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkExactGraft
public import TrueFourCycleIndependentOffNativeTrueLongRootForkPhysicalTips
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- Any nonempty retained arm identifies the common anchor from its first
literal child edge and the root edge. It is not necessary to distinguish
the two exposures by a separate choice or count two orientations. -/
theorem off_native_root_trace_anchor_unique
    (x s x' s' : ℕ) (A A' : List ℕ) (W : DegreeGateWord)
    (hRoot : edge x s=edge x' s')
    (hA : OffShortAliasRimTrace x s A W) (hA' : OffShortAliasRimTrace x' s' A' W)
    (hN : A≠[]) : x=x' ∧ s=s' := by
  rcases edge_eq_iff.mp hRoot with h|h
  · exact h
  obtain ⟨hx,hs⟩ := h
  subst x'
  subst s'
  cases A with
  | nil => exact False.elim (hN rfl)
  | cons y A =>
    cases W with
    | nil => simp [OffShortAliasRimTrace] at hA
    | cons w W =>
      cases A' with
      | nil => simp [OffShortAliasRimTrace] at hA'
      | cons y' A' =>
        have hE : edge x y=edge s y' := hA.2.1.symm.trans hA'.2.1
        rcases edge_eq_iff.mp hE with ⟨hxs,_⟩|⟨_,hy⟩
        · exact ⟨hxs,hxs.symm⟩
        · exact False.elim (hA.2.2.1 hy.symm)

theorem off_native_root_trace_layout_unique
    (x s x' s' : ℕ) (A B A' B' : List ℕ) (V W : DegreeGateWord)
    (hRoot : edge x s=edge x' s')
    (hLA : OffShortAliasRimTrace x s A V) (hRA : OffShortAliasRimTrace x s B W)
    (hLB : OffShortAliasRimTrace x' s' A' V) (hRB : OffShortAliasRimTrace x' s' B' W)
    (hN : A≠[]∨B≠[]) (hND : (x::s::A++B).Nodup)
    (hND' : (x'::s'::A'++B').Nodup) :
    x=x' ∧ s=s' ∧ A=A' ∧ B=B' := by
  have hAnch := hN.elim (off_native_root_trace_anchor_unique x s x' s' A A' V hRoot hLA hLB)
    (off_native_root_trace_anchor_unique x s x' s' B B' W hRoot hRA hRB)
  obtain ⟨rfl,rfl⟩ := hAnch
  have hPart (P Q : List ℕ) (h : (x::s::P++Q).Nodup) :
      (s::P).Nodup ∧ (s::Q).Nodup ∧ x∉s::P ∧ x∉s::Q := by
    obtain ⟨hx,h⟩ := List.nodup_cons.mp h
    obtain ⟨hs,h⟩ := List.nodup_cons.mp h
    obtain ⟨hP,hQ,_⟩ := List.nodup_append'.mp h
    exact ⟨List.nodup_cons.mpr ⟨fun h=>hs (List.mem_append_left _ h),hP⟩,
      List.nodup_cons.mpr ⟨fun h=>hs (List.mem_append_right _ h),hQ⟩,
      fun h=>hx (List.mem_append_left Q h),
      fun h=>hx (by
        rcases List.mem_cons.mp h with he | hQ
        · exact List.mem_append_left Q (List.mem_cons.mpr (Or.inl he))
        · exact List.mem_append_right (s::P) hQ)⟩
  obtain ⟨hA,hB,hXA,hXB⟩ := hPart A B hND
  obtain ⟨hA',hB',hXA',hXB'⟩ := hPart A' B' hND'
  exact ⟨rfl,rfl,
    (off_native_root_link_rim_reads_tips x s A V hLA hA hXA).symm.trans
      (off_native_root_link_rim_reads_tips x s A' V hLB hA' hXA'),
    (off_native_root_link_rim_reads_tips x s B W hRA hB hXB).symm.trans
      (off_native_root_link_rim_reads_tips x s B' W hRB hB' hXB')⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
