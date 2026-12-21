module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldColumnFromDecoder
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Read both ordered local words, including their first crossing
of σ, before assigning any old-label slot. -/
theorem off_short_old_local_suffixes_of_joined
    (x s t y y' : ℕ) (L R L' R' : List ℕ) (W V W' V' : DegreeGateWord)
    (σ : Offer)
    (hLen : L.length=L'.length)
    (hY : (s::L).getLast?=some y) (hY' : (s::L').getLast?=some y')
    (hR : (t::R).reverse.head?=some y) (hR' : (t::R').reverse.head?=some y')
    (hJoin : offShortAliasJoinedRim (s::L) (t::R)=
      offShortAliasJoinedRim (s::L') (t::R'))
    (hL : OffShortAliasRimTrace x s L W) (hV : OffShortAliasRimTrace x t R V)
    (hL' : OffShortAliasRimTrace x s L' W') (hV' : OffShortAliasRimTrace x t R' V') :
    ((σ,edge x s)::W,(σ,edge x t)::V)=((σ,edge x s)::W',(σ,edge x t)::V') := by
  have hMeet := off_short_actual_old_decode_meeting s t L R L' R' y y' hLen hY hY' hJoin
  subst y'
  obtain ⟨hLeft,hRight⟩ := off_short_alias_joined_rim_injective (s::L) (t::R)
    (s::L') (t::R') y (by simp [hLen]) hR hR' hJoin
  have hW := off_short_alias_rim_trace_unique x s L W W' hL
    ((List.cons.inj hLeft).2.symm ▸ hL')
  have hV₀ := off_short_alias_rim_trace_unique x t R V V' hV
    ((List.cons.inj hRight).2.symm ▸ hV')
  rw [hW,hV₀]

/-- Compact line readback for distinct exits. The initial right
exit is the last slot of the line; there is no orientation factor. -/
theorem off_short_old_distinct_array_readback
    {N u : ℕ} (q : Fin (u+1)→Fin N)
    (x x' s s' t t' : ℕ) (M M' : List ℕ)
    (h : List.ofFn (fun i=>(q i).val)=x::s::M++[t])
    (h' : List.ofFn (fun i=>(q i).val)=x'::s'::M'++[t']) :
    x=x' ∧ s=s' ∧ t=t' ∧ M=M' := by
  have hLine := h.symm.trans h'
  simp only [List.cons_append,List.cons.injEq] at hLine
  obtain ⟨hx,hs,hT⟩ := hLine
  have ht : t=t' := by simpa using congrArg List.getLast? hT
  subst t'
  exact ⟨hx,hs,rfl,List.append_cancel_right hT⟩

/-- With a common exit, the first three slots pin the anchor,
σ-extension and common exit, respectively; the closing start is
then re-appended to reconstruct the joined line. -/
theorem off_short_old_shared_array_readback
    {N u : ℕ} (q : Fin (u+1)→Fin N)
    (x x' z z' s s' : ℕ) (M M' : List ℕ)
    (h : List.ofFn (fun i=>(q i).val)=x::z::s::M)
    (h' : List.ofFn (fun i=>(q i).val)=x'::z'::s'::M') :
    x=x' ∧ z=z' ∧ s=s' ∧ (s::M)++[s]=(s'::M')++[s'] := by
  have hLine := h.symm.trans h'
  simp only [List.cons.injEq] at hLine
  obtain ⟨rfl,rfl,rfl,rfl⟩ := hLine
  exact ⟨rfl,rfl,rfl,rfl⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
