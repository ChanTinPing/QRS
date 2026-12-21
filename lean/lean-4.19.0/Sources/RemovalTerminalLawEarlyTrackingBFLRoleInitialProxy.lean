module

public import RemovalTerminalLawEarlyTrackingBFLRoleInitial
public import BookPrivateCavityBFLForwardRegularRole
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity
open scoped BigOperators

theorem bflRole_initialHole_roots_early {y N : ℕ} (u : Fin (y+2+1)→Fin N)
    (i : Fin (y+2)) (hi : i.val≤y) :
    initialHoleRoots u i=u ⟨i.val,by omega⟩ := by
  change u (swapInitialHole y i.castSucc)=_
  have h₁ : (i.castSucc : Fin (y+2+1)) ≠ ⟨y+1,by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  have h₂ : (i.castSucc : Fin (y+2+1)) ≠ ⟨y+2,by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  rw [swapInitialHole,Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  rfl

theorem bflRole_initialHole_roots_last {y N : ℕ} (u : Fin (y+2+1)→Fin N) :
    initialHoleRoots u (Fin.last (y+1))=u ⟨y+2,by omega⟩ := by
  change u (swapInitialHole y (Fin.last (y+1)).castSucc)=_
  simp [swapInitialHole,show (Fin.last (y+1)).castSucc=(⟨y+1,by omega⟩ : Fin (y+2+1)) by rfl]

theorem bflRole_initialHole_proxy_restrict
    (s t : LadderState) (hl : (bflRole_initialSeed s).last≤t.last)
    {N : ℕ} (u : Fin (t.last+1)→Fin N) :
    initialHoleRoots (bflRestrict (bflRole_initialSeed s) t hl u)=
      sideRoleRestrict (regularRoleProxy s) t (regularRoleTargetLabel s.last 0)
        (fun i hi => by
          change i≤s.last+1 at hi
          change s.last+2≤t.last at hl
          unfold regularRoleTargetLabel
          split <;> omega) u := by
  funext i
  by_cases h : i.val≤s.last
  · refine (bflRole_initialHole_roots_early (y := s.last)
      (bflRestrict (bflRole_initialSeed s) t hl u) i h).trans ?_
    simp [sideRoleRestrict,bflRestrict,regularRoleTargetLabel,h]
    exact congrArg u (Fin.ext rfl)
  · have hi : i=Fin.last (s.last+1) := by ext; simp; omega
    subst i
    refine (bflRole_initialHole_roots_last (y := s.last)
      (bflRestrict (bflRole_initialSeed s) t hl u)).trans ?_
    simp [sideRoleRestrict,bflRestrict,regularRoleTargetLabel]
    exact congrArg u (Fin.ext rfl)

set_option maxHeartbeats 1500000 in
theorem bflRole_initial_nonadjacent_numerator {N : ℕ}
    (s t : LadderState) (w : List LadderLetter) (hs : LadderGood s)
    (hr : ladderRun (bflRole_initialSeed s) w=some t)
    (a b : Fin N) (T : Finset Offer) (g : Graph) :
    let P := regularRoleProxy s
    let ht := (ladderRun_good_count _ _ _ (bflRole_initialSeed_good s hs) hr).1
    bflRoleNumerator t ht.1 N a b T g (s.last,s.last+2) =
      ∑ e∈ladderLiveRoster P (regularRoleProxy_good s hs).1 N a b g,
        ((trackingWedges T g (canonicalEdge (bflVertex P e s.last)
          (bflVertex P e (s.last+1)))).card:ℝ) *
        ((fullSideLadderRoster t ht (regularRoleRoots s.last 0)
          (sideRoleChooseRoot P (regularRoleTargetLabel s.last 0) e) g).card:ℝ) := by
  have ha : ladderStep s .escape=some (ladderAppend s none) := rfl
  have hb : ladderRun (ladderAppend s none) (.one :: List.replicate 0 .zero)=
      some (bflRole_initialSeed s) := by simp [ladderRun,ladderStep,ladderAppend,bflRole_initialSeed]
  simpa only [Nat.add_zero] using regular_side_role_numerator_exact s
    (ladderAppend s none) (bflRole_initialSeed s) t .escape 0 w hs ha hb hr a b T g

end JSP960.RemovalTerminalLaw
