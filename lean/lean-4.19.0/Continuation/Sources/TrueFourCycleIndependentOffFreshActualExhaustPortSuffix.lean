module

public import TrueFourCycleIndependentOffFreshStructuralPortReadback
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Once the actual shared-cut anchor and physical entry are known,
exhaustion of the fixed-port cell is a literal raw suffix identity,
not an independent estimate for this cell. -/
theorem off_fresh_actual_exhaust_one_port_suffix
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (G : Graph) (T : Finset Offer) (hTyped : degreeGateTyped S T)
    (hLive : ∀ τ∈T,Eligible G τ) (complete : ∀ τ,Eligible G τ → τ∈T)
    (e : Edge) (he : e∈S.graph) (k a x : ℕ) (base : Offer) :
    let L := offFreshActualFormalSteps S hs e he
    let f := offFreshFormalEnd (0,1) (L.take k)
    let W := degreeGateResourceAddress S hs e he
    offFreshIncidentFormal a f →
    (∀ q∈L.drop k,offFreshIncidentFormal a q.2) →
    degreeGatePaintEdge S.φ f=canonicalEdge (S.φ a) x →
    let Y := (degreeGateOrientedWords (S.φ a,x) (W.drop k)).map Prod.fst
    (x::Y).IsChain (offFreshPhysicalLink G (S.φ a)) ∧
    W.drop k=offFreshReverseWord (S.φ a) (offFreshTotalFace (S.φ a) base) x Y := by
  intro L f W hA hAnchor hP Y
  have hF : OffFreshFormalFocus S a x f := by
    rcases hA with h|h
    · let b := f.2
      have hp : f=(a,b) := Prod.ext h.symm rfl
      have hT := off_fresh_formal_focus_paint S a (S.φ b) f ⟨b,Or.inl hp,rfl⟩
      exact ⟨b,Or.inl hp,off_fresh_fixed_anchor_state_injective (S.φ a) (hT.symm.trans hP)⟩
    · let b := f.1
      have hp : f=(b,a) := Prod.ext rfl h.symm
      have hT := off_fresh_formal_focus_paint S a (S.φ b) f ⟨b,Or.inr hp,rfl⟩
      exact ⟨b,Or.inr hp,off_fresh_fixed_anchor_state_injective (S.φ a) (hT.symm.trans hP)⟩
  have hPath : offFreshFormalBirthPath f (L.drop k) :=
    (off_fresh_formal_birth_path_append (0,1) (L.take k) (L.drop k)).mp
      (by simpa only [List.take_append_drop] using (off_fresh_actual_formal_steps_spec S hs e he).2.2) |>.2
  let Q := (L.drop k).map (fun q=>S.φ q.1.c)
  obtain ⟨hQ,hRaw⟩ := off_fresh_formal_path_exhausts_reverse_arm S G T hTyped hLive complete
    a base (L.drop k) f x hF hPath
    (fun q hq => (off_fresh_actual_formal_steps_live S hs e he q (List.mem_of_mem_drop hq)).1)
    hAnchor
  have hRaw' : W.drop k=offFreshReverseWord (S.φ a) (offFreshTotalFace (S.φ a) base) x Q :=
    (off_fresh_actual_formal_drop_paint_raw S hs e he k).symm.trans hRaw
  have hY : Y=Q := by
    change (degreeGateOrientedWords (S.φ a,x) (W.drop k)).map Prod.fst=Q
    rw [hRaw']
    exact off_fresh_reverse_word_tops_from_link G (S.φ a) base Q x hQ
  rw [hY]
  exact ⟨hQ,hRaw'⟩

#print axioms off_fresh_actual_exhaust_one_port_suffix
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
