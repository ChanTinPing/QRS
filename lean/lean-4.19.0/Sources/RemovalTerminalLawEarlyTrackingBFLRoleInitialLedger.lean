module

public import RemovalTerminalLawEarlyTrackingBFLRoleInitialProxy
public import BookPrivateCavityBFLForwardSideRoleInterface
public import RemovalTerminalLawEarlyTrackingBFLRoleInteriorRelative
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity

theorem bflRole_initial_seed_word (s : LadderState) :
    ladderRun (ladderAppend s none) [.one]=some (bflRole_initialSeed s) := by
  simp [bflRole_initialSeed,ladderRun,ladderStep,ladderAppend]

theorem bflRole_initial_proxy_geometry (s t : LadderState) (w : List LadderLetter) (hs : LadderGood s)
    (hr : ladderRun (bflRole_initialSeed s) w=some t) :
    BFLSideRoleGeometry (regularRoleProxy s) t (regularRoleRoots s.last 0)
      (regularRoleTargetLabel s.last 0) :=
  regular_side_role_geometry s (ladderAppend s none) (bflRole_initialSeed s) t .escape 0 w hs
    rfl (bflRole_initial_seed_word s) hr

set_option maxHeartbeats 1600000 in
theorem bflRole_initial_pin_live {N : ℕ} (s : LadderState) (hs : LadderGood s)
    (a b d : Fin N) (g : Graph) (f : Fin (s.last+2)→Fin N)
    (hf : f∈ladderLiveRoster (regularRoleProxy s) (regularRoleProxy_good s hs).1 N a b g) :
    ∀ e∈(bflRole_initialSeed s).edges,
      e.1≤s.last ∨ e.1=s.last+2 → e.2≤s.last ∨ e.2=s.last+2 →
      canonicalEdge (bflVertex (bflRole_initialSeed s) (insertInitialHole f d) e.1)
        (bflVertex (bflRole_initialSeed s) (insertInitialHole f d) e.2)∈g := by
  let P := regularRoleProxy s
  let S := bflRole_initialSeed s
  let J := regularRoleRoots s.last 0
  have hG := bflRole_initial_proxy_geometry s S [] hs rfl
  have hF := (bflRootedCopies_mem_iff P (regularRoleProxy_good s hs).1 N a b g f).mp hf
  have hI (i : ℕ) : i∈J ↔ i≤s.last ∨ i=s.last+2 := by
    simp [J,regularRoleRoots,or_comm]
  have hB (i : ℕ) (hi : i≤s.last) :
      bflVertex S (insertInitialHole f d) i=bflVertex P f i := by
    unfold bflVertex
    rw [dite_eq_left (by change i<s.last+2+1; omega : i<S.last+1),
      dite_eq_left (by change i<s.last+1+1; omega : i<P.last+1)]
    exact congrArg (fun x : Fin N => x.val) (insertInitialHole_early f d i hi)
  have hLast : bflVertex S (insertInitialHole f d) (s.last+2)=bflVertex P f (s.last+1) := by
    unfold bflVertex
    rw [dite_eq_left (by change s.last+2<s.last+2+1; omega : s.last+2<S.last+1),
      dite_eq_left (by change s.last+1<s.last+1+1; omega : s.last+1<P.last+1)]
    exact congrArg (fun x : Fin N => x.val) (insertInitialHole_last f d)

  intro e he h₁ h₂
  have hroot : e∈S.edges.filter (fun x => x.1∈J ∧ x.2∈J) :=
    Finset.mem_filter.mpr ⟨he,(hI _).mpr h₁,(hI _).mpr h₂⟩
  have hOld : e=(s.last,s.last+2) ∨ e∈s.edges := by
    have hM := (regularRoleProxy_edge_map s hs 0)
    dsimp only at hM
    rw [←hG.edges,hM,Nat.add_zero] at hroot
    exact Finset.mem_insert.mp hroot
  rcases hOld with rfl|he'
  · have hEd : (s.last,s.last+1)∈P.edges := Finset.mem_insert_self ..
    change canonicalEdge (bflVertex S (insertInitialHole f d) s.last)
      (bflVertex S (insertInitialHole f d) (s.last+2))∈g
    rw [hLast,hB s.last le_rfl]
    exact hF.2.2.2 _ hEd
  · have hb := hs.2.1 _ he'
    rw [hB _ (hb.1.le.trans hb.2),hB _ hb.2]
    apply hF.2.2.2
    exact Finset.mem_insert_of_mem he'

set_option maxHeartbeats 2300000 in
theorem bflRole_initial_proxy_fiber_bounds (s t : LadderState) (w : List LadderLetter)
    (hs : LadderGood s) (hr : ladderRun (bflRole_initialSeed s) w=some t)
    {N : ℕ} (a b : Fin N) (g : Graph) (f : Fin (s.last+2)→Fin N)
    (hf : f∈ladderLiveRoster (regularRoleProxy s) (regularRoleProxy_good s hs).1 N a b g)
    (dLo dHi cLo cHi B : ℕ) (hB : s.last+2+w.length+1≤B)
    (H : BFLForwardHostBounds (N:=N) g dLo dHi cLo cHi) :
    let ht := (ladderRun_good_count _ _ _ (bflRole_initialSeed_good s hs) hr).1
    let Y := (fullSideLadderRoster t ht (regularRoleRoots s.last 0)
      (sideRoleChooseRoot (regularRoleProxy s) (regularRoleTargetLabel s.last 0) f) g).card
    (cLo-B)*(w.map (choiceFactor (dLo-B) (cLo-B))).prod≤Y ∧
      Y≤cHi*(w.map (choiceFactor dHi cHi)).prod := by
  classical
  let P := regularRoleProxy s
  let S := bflRole_initialSeed s
  let J := regularRoleRoots s.last 0
  let σ := regularRoleTargetLabel s.last 0
  let ht := (ladderRun_good_count S t w (bflRole_initialSeed_good s hs) hr).1
  have hl : S.last≤t.last := by rw [(ladderRun_good_count S t w (bflRole_initialSeed_good s hs) hr).2.1]; omega
  have hG := bflRole_initial_proxy_geometry s t w hs hr
  have ⟨hin,ha,hb,_⟩ := (bflRootedCopies_mem_iff P (regularRoleProxy_good s hs).1 N a b g f).mp hf
  have hLive := bflRole_initial_pin_live s hs a b a g f hf
  have H' := bflRole_initial_fiber_bounds s t w hs hr g (insertInitialHole f a)
    (by rw [insertInitialHole_roots]; exact hin) hLive dLo dHi cLo cHi B hB H
  dsimp only at H' ⊢
  simp only [insertInitialHole_roots] at H'
  let R (x y : Fin N) := restrictedRoster t ht.1 N x y g
    (fun u => initialHoleRoots (bflRestrict S t hl u)=f)
  change (cLo-B)*(w.map (choiceFactor (dLo-B) (cLo-B))).prod ≤ (R (f ⟨0,by omega⟩) (f ⟨1,by omega⟩)).card ∧
    (R (f ⟨0,by omega⟩) (f ⟨1,by omega⟩)).card ≤ cHi*(w.map (choiceFactor dHi cHi)).prod at H'
  have hfa : f ⟨0,by omega⟩ = a := ha
  have hfb : f ⟨1,by omega⟩ = b := hb
  rw [hfa,hfb] at H'
  have hEq := sideRole_fiber_eq_forward P t (regularRoleProxy_good s hs) ht σ hG.bound hG.root0
    hG.root1 J hG.rootImage hG.edges a b g f hf (sideRoleChooseRoot P σ f)
    (sideRoleChooseRoot_spec P σ hG.injective f)
  have hEq' : R a b = fullSideLadderRoster t ht J (sideRoleChooseRoot P σ f) g := by
    refine Eq.trans ?_ hEq
    unfold R restrictedRoster
    ext u
    simp only [Finset.mem_filter]



    have hP : initialHoleRoots (bflRestrict S t hl u) = sideRoleRestrict P t σ hG.bound u :=
      bflRole_initialHole_proxy_restrict s t hl u
    constructor
    · rintro ⟨hu, hv⟩
      exact ⟨hu, hP.symm.trans hv⟩
    · rintro ⟨hu, hv⟩
      exact ⟨hu, hP.trans hv⟩

  change _≤(fullSideLadderRoster t ht J (sideRoleChooseRoot P σ f) g).card ∧
    (fullSideLadderRoster t ht J (sideRoleChooseRoot P σ f) g).card≤_
  rw [←hEq']
  exact H'

end JSP960.RemovalTerminalLaw
