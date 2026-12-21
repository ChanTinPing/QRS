module

public import RemovalTerminalLawEarlyTrackingBFLRoleInterior
public import BookPrivateCavityBFLForwardInitial
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity

/-- Actual role fibres with a nonchronological root set. The old tests are
paid pointwise by the base copy, not dropped from the target graph. -/
theorem bflRole_root_filtered_exact (t : LadderState) (ht : LadderGood t)
    (I : Finset ℕ) (N : ℕ) (a b : Fin N) (g : Graph)
    (P : (Fin (t.last+1)→Fin N)→Prop)
    (hI : ∀ u, P u → ∀ e∈t.edges, e.1∈I → e.2∈I →
      canonicalEdge (bflVertex t u e.1) (bflVertex t u e.2)∈g) :
    restrictedRoster t ht.1 N a b g P =
      restrictedRoster (rootFilteredLadder I t) ht.1 N a b g P := by
  classical
  ext u
  let W : Finset (Fin (t.last+1) → Fin N) := ladderLiveRoster t ht.1 N a b g
  let W' : Finset (Fin (t.last+1) → Fin N) := ladderLiveRoster (rootFilteredLadder I t) ht.1 N a b g
  have hB := bflRootedCopies_mem_iff t ht.1 N a b g u
  have hB' := bflRootedCopies_mem_iff (rootFilteredLadder I t) ht.1 N a b g u
  change u ∈ W ↔ _ at hB
  change u ∈ W' ↔ _ at hB'
  change u ∈ W.filter P ↔ u ∈ W'.filter P
  rw [Finset.mem_filter (s:=W),Finset.mem_filter (s:=W'),hB,hB']
  constructor
  · rintro ⟨⟨hin,ha,hb,hg⟩,hP⟩
    exact ⟨⟨hin,ha,hb,fun e he => hg e (Finset.mem_filter.mp he).1⟩,hP⟩
  · rintro ⟨⟨hin,ha,hb,hg⟩,hP⟩
    refine ⟨⟨hin,ha,hb,?_⟩,hP⟩
    intro e he
    by_cases h : e.1∈I ∧ e.2∈I
    · exact hI u hP e he h.1 h.2
    · exact hg e (Finset.mem_filter.mpr ⟨he,h⟩)

theorem bflRole_initialHole_agree {y N : ℕ}
    (u v : Fin (y+2+1)→Fin N) (h : initialHoleRoots u=initialHoleRoots v)
    (i : ℕ) (hi : i≤y ∨ i=y+2) :
    u ⟨i,by omega⟩ = v ⟨i,by omega⟩ := by
  have hu := congrFun (insertInitialHole_recovers u) ⟨i,by omega⟩
  have hv := congrFun (insertInitialHole_recovers v) ⟨i,by omega⟩
  rw [←hu,←hv]
  rcases hi with hi | rfl
  · simp only [insertInitialHole_early _ _ _ hi,h]
  · simp only [insertInitialHole_last,h]

def bflRole_initialSeed (s : LadderState) : LadderState :=
  ladderAppend (ladderAppend s none) (some s.last)

theorem bflRole_initialSeed_good (s : LadderState) (hs : LadderGood s) :
    LadderGood (bflRole_initialSeed s) := by
  apply (ladderAppend_good_count _ _ (ladderAppend_good_count s none hs (by simp)).1 ?_).1
  intro i hi
  have h : s.last=i := by simpa using hi
  change i<s.last+1
  omega

set_option maxHeartbeats 1800000 in
theorem bflRole_initial_exact (s t : LadderState) (w : List LadderLetter)
    (hs : LadderGood s) (hr : ladderRun (bflRole_initialSeed s) w=some t)
    {N : ℕ} (a b : Fin N) (g : Graph) (v : Fin (s.last+2+1)→Fin N)
    (hv : ∀ e∈(bflRole_initialSeed s).edges,
      e.1≤s.last ∨ e.1=s.last+2 → e.2≤s.last ∨ e.2=s.last+2 →
      canonicalEdge (bflVertex (bflRole_initialSeed s) v e.1)
        (bflVertex (bflRole_initialSeed s) v e.2)∈g) :
    let ss := bflRole_initialSeed s
    let ht := (ladderRun_good_count ss t w (bflRole_initialSeed_good s hs) hr).1
    let hl : ss.last≤t.last := by rw [(ladderRun_good_count ss t w (bflRole_initialSeed_good s hs) hr).2.1]; omega
    let P := fun u => initialHoleRoots (bflRestrict ss t hl u)=initialHoleRoots v
    restrictedRoster t ht.1 N a b g P =
      restrictedRoster (rootFilteredLadder (Finset.range (s.last+1)∪{s.last+2}) t) ht.1 N a b g P := by
  dsimp only
  refine bflRole_root_filtered_exact t (ladderRun_good_count _ _ _ (bflRole_initialSeed_good s hs) hr).1 _ N a b g _ ?_
  intro u hu e he h₁ h₂
  have h₁' : e.1≤s.last ∨ e.1=s.last+2 := by simpa [Nat.lt_succ_iff,or_comm] using h₁
  have h₂' : e.2≤s.last ∨ e.2=s.last+2 := by simpa [Nat.lt_succ_iff,or_comm] using h₂
  let ss := bflRole_initialSeed s
  have h1 : e.1≤ss.last := by change e.1≤s.last+2; omega
  have h2 : e.2≤ss.last := by change e.2≤s.last+2; omega
  have hS : e∈ss.edges := (bflRole_run_old ss t (bflRole_initialSeed_good s hs) w hr e h2).mp he
  have q₁ := bflRole_initialHole_agree _ _ hu e.1 h₁'
  have q₂ := bflRole_initialHole_agree _ _ hu e.2 h₂'
  have hLive := hv e hS h₁' h₂'
  have hl : (bflRole_initialSeed s).last ≤ t.last := by
    rw [(ladderRun_good_count _ _ _ (bflRole_initialSeed_good s hs) hr).2.1]
    omega
  rw [←bflVertex_restrict_eq (bflRole_initialSeed s) t hl u e.1 h1,
    ←bflVertex_restrict_eq (bflRole_initialSeed s) t hl u e.2 h2]
  unfold bflVertex at hLive ⊢
  rw [dite_eq_left (by change e.1<s.last+2+1; omega : e.1<(bflRole_initialSeed s).last+1),
    dite_eq_left (by change e.2<s.last+2+1; omega : e.2<(bflRole_initialSeed s).last+1)]
  rw [dite_eq_left (by change e.1<s.last+2+1; omega : e.1<(bflRole_initialSeed s).last+1),
    dite_eq_left (by change e.2<s.last+2+1; omega : e.2<(bflRole_initialSeed s).last+1)] at hLive
  have hEdge := congrArg₂ (fun (x y : Fin N) => canonicalEdge x.val y.val) q₁ q₂
  exact hEdge.symm ▸ hLive

set_option maxHeartbeats 1800000 in
theorem bflRole_initial_fiber_bounds (s t : LadderState) (w : List LadderLetter)
    (hs : LadderGood s) (hr : ladderRun (bflRole_initialSeed s) w=some t)
    {N : ℕ} (g : Graph) (v : Fin (s.last+2+1)→Fin N)
    (hin : Function.Injective (initialHoleRoots v))
    (hv : ∀ e∈(bflRole_initialSeed s).edges,
      e.1≤s.last ∨ e.1=s.last+2 → e.2≤s.last ∨ e.2=s.last+2 →
      canonicalEdge (bflVertex (bflRole_initialSeed s) v e.1)
        (bflVertex (bflRole_initialSeed s) v e.2)∈g)
    (dLo dHi cLo cHi B : ℕ) (hB : s.last+2+w.length+1≤B)
    (H : BFLForwardHostBounds (N:=N) g dLo dHi cLo cHi) :
    let ss := bflRole_initialSeed s
    let ht := (ladderRun_good_count ss t w (bflRole_initialSeed_good s hs) hr).1
    let hl : ss.last≤t.last := by rw [(ladderRun_good_count ss t w (bflRole_initialSeed_good s hs) hr).2.1]; omega
    let f := initialHoleRoots v
    let a := f ⟨0,by omega⟩; let b := f ⟨1,by omega⟩
    let F := restrictedRoster t ht.1 N a b g (fun u => initialHoleRoots (bflRestrict ss t hl u)=f)
    (cLo-B)*(w.map (choiceFactor (dLo-B) (cLo-B))).prod≤F.card ∧
      F.card≤cHi*(w.map (choiceFactor dHi cHi)).prod := by
  dsimp only
  rw [bflRole_initial_exact s t w hs hr _ _ g v hv]
  exact bfl_initial_forward_count s t w hs hr g (initialHoleRoots v) hin dLo dHi cLo cHi B hB H

end JSP960.RemovalTerminalLaw
