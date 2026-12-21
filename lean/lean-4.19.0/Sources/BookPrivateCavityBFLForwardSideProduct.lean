module

public import BookPrivateCavityBFLForwardSideRosterEquiv
public import BookPrivateCavityBFLForwardScaling
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival

/-- The finite actual side-chart followed by its full chronological suffix.
All root constraints remain on the actual chosen core and hence on every
concrete extension. -/
theorem bfl_side_forward_actual_product {j N : ℕ} (F : ForwardSideFan j)
    (s t : LadderState) (w : List LadderLetter) (hs : LadderGood s)
    (hw : ladderRun s w=some t) (I : Finset ℕ) (hI : F.RootCompatible I)
    (h0 : 0∈I) (h1 : 1∈I)
    (hCov : I ∪ (Finset.univ : Finset (Fin (j+1))).image F.label = Finset.range (s.last+1))
    (hEdges : forwardCoreTests s I=F.edges)
    (root : ℕ→Fin N) (g : Graph) (dLo dHi cLo cHi B : ℕ)
    (hB : s.last+w.length+1≤B) (H : BFLForwardHostBounds (N:=N) g dLo dHi cLo cHi) :
    let ht := (ladderRun_good_count _ _ _ hs hw).1;
    let A := rootedExtCount (sideFullRoster F I root) (sideImageTests F root) g;
    let Y := ((fullSideLadderRoster t ht I root g).card:ℝ);
    A*((w.map (choiceFactor (dLo-B) (cLo-B))).prod:ℝ)≤Y ∧
      Y≤A*((w.map (choiceFactor dHi cHi)).prod:ℝ) := by
  classical
  dsimp only
  have hIb (i : ℕ) (hi : i∈I) : i≤s.last := by
    have hi' : i∈Finset.range (s.last+1) :=
      hCov ▸ Finset.mem_union_left ((Finset.univ : Finset (Fin (j+1))).image F.label) hi
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')
  have h := bfl_forward_from_root_core I s t w hs hw hIb (root 0) (root 1) g
    (fun u => ∀ i∈I, bflVertex s u i=(root i).val) dLo dHi cLo cHi B hB H
  dsimp only at h
  rw [sideFull_roster_ladder_count F s hs I hI h0 h1 hCov hEdges root g]
  have hRestrict : ∀ (u : Fin (t.last+1)→Fin N) i, i∈I →
      bflVertex s (bflRestrict s t (by rw [(ladderRun_good_count _ _ _ hs hw).2.1]; omega) u) i =
      bflVertex t u i := by
    intro u i hi
    have hin := hIb i hi
    have htL := (ladderRun_good_count _ _ _ hs hw).2.1
    unfold bflVertex bflRestrict
    rw [dite_eq_left (show i<s.last+1 by omega),dite_eq_left (show i<t.last+1 by omega)]
    rfl
  have hPred : (fun u : Fin (t.last+1)→Fin N => ∀ i∈I, bflVertex s
      (bflRestrict s t (by rw [(ladderRun_good_count _ _ _ hs hw).2.1]; omega) u) i=(root i).val) =
      (fun u => ∀ i∈I, bflVertex t u i=(root i).val) := by
    funext u
    apply propext
    constructor <;> intro hu i hi
    · exact (hRestrict u i hi).symm.trans (hu i hi)
    · exact (hRestrict u i hi).trans (hu i hi)
  unfold fullSideLadderRoster
  have hEq : restrictedRoster (rootFilteredLadder I t)
      (ladderRun_good_count _ _ _ hs hw).1.1 N (root 0) (root 1) g
      (fun u => ∀ i∈I,bflVertex s (bflRestrict s t
        (by rw [(ladderRun_good_count _ _ _ hs hw).2.1]; omega) u) i=(root i).val) =
      restrictedRoster (rootFilteredLadder I t) (ladderRun_good_count _ _ _ hs hw).1.1
        N (root 0) (root 1) g (fun u => ∀ i∈I,bflVertex t u i=(root i).val) := by
    apply congrArg (restrictedRoster (rootFilteredLadder I t) _ N (root 0) (root 1) g)
    exact hPred
  rw [hEq] at h
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2⟩

end JSP960.BookPrivateCavity

