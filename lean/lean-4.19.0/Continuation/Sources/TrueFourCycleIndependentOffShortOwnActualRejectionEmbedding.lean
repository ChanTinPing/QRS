module

public import TrueFourCycleIndependentOffShortOwnActualStoppedRejection
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The rejected decorated chain forgets only its redundant recorded
starts. Those starts are reconstructed from the port and subsequent
children; the projection to the actual rejected words is injective. -/
def offShortDecoratedToMoves {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) (f e : CutEdge G) (k : ℕ) :
    {D : List (OffNativeTrunkStep G T) // D.length=k ∧ offNativeTrunkChain hw f D e}
      ↪ List (OffFreshBackwardMove G T) where
  toFun := fun x=>x.val.map OffNativeTrunkStep.move
  inj' := by
    intro x y h
    apply Subtype.ext
    apply off_native_decorated_raw_injective hw x.val y.val f e e x.property.2 y.property.2
    have hh := congrArg (List.map (fun b : OffFreshBackwardMove G T=> (b.1.val,b.2.val))) h
    simpa [List.map_map,Function.comp_def,OffNativeTrunkStep.move,OffNativeTrunkStep.raw] using hh

/-- Every genuine compatible-window rejection of an actual local
port is paid by the already constructed native rejected word bank.
The inequality is unsigned and does not discard a sign in the
retained sum. -/
theorem off_short_original_rejected_at_port_count
    (N d a b k : ℕ) (G : Graph)
    (p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G) (e : CutEdge G) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(mem_filter.mp h).2
    let s := offShortActualLocalStart N d a b G p
    let f := offShortActualLocalPivot N d a b G p
    ∀ A : Finset {D : List (OffNativeTrunkStep G T) //
      D.length=k ∧ offNativeTrunkChain hw f D e},
      (∀ D∈A,∃ j<k,offFreshActualBadLabelAt s (D.val.map OffNativeTrunkStep.move) j) →
      A.card≤(offShortActualLocalRejectedWords N d a b G p k).card := by
  intro T hw s f A hA
  let E := offShortDecoratedToMoves hw f e k
  have hs : s.1=f := rfl
  have hSub : A.map E⊆offShortActualLocalRejectedWords N d a b G p k := by
    intro W hW
    obtain ⟨D,hD,rfl⟩ := Finset.mem_map.mp hW
    have hLeg : offFreshActualBackwardLegal hw s (D.val.map OffNativeTrunkStep.move) :=
      off_native_decorated_moves_legal hw D.val s e (hs.symm ▸ D.property.2)
    exact off_short_actual_local_rejected_words_spec N d a b G p _ k
      (by simpa [E,offShortDecoratedToMoves] using D.property.1) hLeg (hA D hD)
  simpa using Finset.card_le_card hSub


/-- Summing over the original root does not introduce another copy of
the rejection debt: the complete backward word determines that root. -/
def offShortDecoratedAllRootsToMoves {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) (f : CutEdge G) (k : ℕ) :
    (Σ e : CutEdge G, {D : List (OffNativeTrunkStep G T) //
      D.length=k ∧ offNativeTrunkChain hw f D e}) ↪
        List (OffFreshBackwardMove G T) where
  toFun := fun x=>x.2.val.map OffNativeTrunkStep.move
  inj' := by
    rintro ⟨e,D⟩ ⟨e',D'⟩ hEq
    have hMap := congrArg (List.map (fun b : OffFreshBackwardMove G T=> (b.1.val,b.2.val))) hEq
    have hRaw : D.val.map OffNativeTrunkStep.raw=D'.val.map OffNativeTrunkStep.raw := by
      simpa [List.map_map,Function.comp_def,OffNativeTrunkStep.move,OffNativeTrunkStep.raw] using hMap
    have hEnd := off_native_decorated_raw_end hw D.val f e D.property.2
    have hEnd' := off_native_decorated_raw_end hw D'.val f e' D'.property.2
    have he : e=e' := Subtype.ext (hEnd.symm.trans
      ((congrArg (degreeGateWordEnd f.val) hRaw).trans hEnd'))
    subst e'
    have hD : D=D' := Subtype.ext (off_native_decorated_raw_injective hw _ _ _ _ _
      D.property.2 D'.property.2 hRaw)
    subst D'
    rfl

theorem off_short_original_rejected_all_roots_at_port_count
    (N d a b k : ℕ) (G : Graph)
    (p : degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(mem_filter.mp h).2
    let s := offShortActualLocalStart N d a b G p
    let f := offShortActualLocalPivot N d a b G p
    ∀ A : Finset (Σ e : CutEdge G, {D : List (OffNativeTrunkStep G T) //
      D.length=k ∧ offNativeTrunkChain hw f D e}),
      (∀ D∈A,∃ j<k,offFreshActualBadLabelAt s (D.2.val.map OffNativeTrunkStep.move) j) →
      A.card≤(offShortActualLocalRejectedWords N d a b G p k).card := by
  intro T hw s f A hA
  let E := offShortDecoratedAllRootsToMoves hw f k
  have hs : s.1=f := rfl
  have hSub : A.map E⊆offShortActualLocalRejectedWords N d a b G p k := by
    intro W hW
    obtain ⟨D,hD,rfl⟩ := Finset.mem_map.mp hW
    have hLeg : offFreshActualBackwardLegal hw s (D.2.val.map OffNativeTrunkStep.move) :=
      off_native_decorated_moves_legal hw D.2.val s D.1 (hs.symm ▸ D.2.property.2)
    exact off_short_actual_local_rejected_words_spec N d a b G p _ k
      (by simpa [E,offShortDecoratedAllRootsToMoves] using D.2.property.1) hLeg (hA D hD)
  simpa using Finset.card_le_card hSub

end
end JSP960.TrueFourCycle
