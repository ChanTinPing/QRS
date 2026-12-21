module

public import BookPrivateCavityBFLForwardInitialHole
@[expose] public section
namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess

def rootFilteredLadder (I : Finset ℕ) (s : LadderState) : LadderState :=
  { s with edges := forwardCoreTests s I }

theorem rootFilteredLadder_good (I : Finset ℕ) (s : LadderState) (hs : LadderGood s) :
    LadderGood (rootFilteredLadder I s) := by
  refine ⟨hs.1,?_,hs.2.2⟩
  intro e he
  exact hs.2.1 e (Finset.mem_filter.mp he).1

theorem rootFilteredLadder_append (I : Finset ℕ) (s : LadderState) (v : Option ℕ)
    (hb : ∀ i∈I, i ≤ s.last) :
    rootFilteredLadder I (ladderAppend s v) = ladderAppend (rootFilteredLadder I s) v := by
  have h : s.last+1 ∉ I := fun hh => by have := hb _ hh; omega
  cases v <;> simp [rootFilteredLadder,forwardCoreTests,ladderAppend,Finset.filter_insert,h]

theorem rootFilteredLadder_step (I : Finset ℕ) (s t : LadderState) (c : LadderLetter)
    (hb : ∀ i∈I, i ≤ s.last) (h : ladderStep s c = some t) :
    ladderStep (rootFilteredLadder I s) c = some (rootFilteredLadder I t) := by
  cases c with
  | escape =>
    simp only [ladderStep,Option.some.injEq] at h
    subst t
    simp only [ladderStep,rootFilteredLadder_append I s none hb]
  | one =>
    simp only [ladderStep,Option.some.injEq] at h
    subst t
    change some (ladderAppend (rootFilteredLadder I s) (some (s.last-1))) = _
    rw [rootFilteredLadder_append I s _ hb]
  | zero =>
    by_cases hS : 3 ≤ s.last
    · simp only [ladderStep,hS,ite_true] at h
      change (if 3 ≤ s.last then
        s.other.map (fun x => ladderAppend (rootFilteredLadder I s) (some x)) else none) = _
      rw [ite_eq_left hS]
      cases ho : s.other with
      | none => simp [ho] at h
      | some x =>
        rw [ho] at h
        change some (ladderAppend s (some x)) = some t at h
        simp only [Option.some.injEq] at h
        subst t
        simp [rootFilteredLadder_append I s _ hb]
    · simp [ladderStep,hS] at h

theorem rootFilteredLadder_run (I : Finset ℕ) (s t : LadderState) (w : List LadderLetter)
    (hb : ∀ i∈I, i ≤ s.last) (hs : LadderGood s) (h : ladderRun s w = some t) :
    ladderRun (rootFilteredLadder I s) w = some (rootFilteredLadder I t) := by
  induction w generalizing s with
  | nil =>
    simp [ladderRun] at h
    subst t
    rfl
  | cons c w ih =>
    cases hu : ladderStep s c with
    | none => simp [ladderRun,hu] at h
    | some u =>
      have hg := ladderStep_good_count s u c hs hu
      have hu' := rootFilteredLadder_step I s u c hb hu
      rw [ladderRun,hu']
      exact ih u (fun i hi => (hb i hi).trans (by omega)) hg.1 (by simpa [ladderRun,hu] using h)

theorem bfl_initial_forward_count (s t : LadderState) (w : List LadderLetter)
    (hs : LadderGood s)
    (h : ladderRun (ladderAppend (ladderAppend s none) (some s.last)) w = some t)
    {N : ℕ} (g : Graph) (f : Fin (s.last+2) → Fin N) (hf : Function.Injective f)
    (dLo dHi cLo cHi B : ℕ) (hB : s.last+2+w.length+1 ≤ B)
    (H : BFLForwardHostBounds (N:=N) g dLo dHi cLo cHi) :
    let I := Finset.range (s.last+1) ∪ {s.last+2};
    let tt := rootFilteredLadder I t;
    let ss := ladderAppend (ladderAppend s none) (some s.last);
    let hg := (ladderAppend_good_count _ _ (ladderAppend_good_count _ _ hs (by simp)).1
      (by
        intro i hi
        have he : s.last=i := by simpa using hi
        change i < s.last+1
        omega)).1;
    let R := restrictedRoster tt (ladderRun_good_count _ _ _ hg h).1.1 N
      (f ⟨0,by omega⟩) (f ⟨1,by omega⟩) g
      (fun u => initialHoleRoots (bflRestrict ss t
        (by exact Nat.le.intro ((ladderRun_good_count _ _ _ hg h).2.1).symm) u)=f);
    (cLo-B)*(w.map (choiceFactor (dLo-B) (cLo-B))).prod ≤ R.card ∧
      R.card ≤ cHi*(w.map (choiceFactor dHi cHi)).prod := by
  let I : Finset ℕ := Finset.range (s.last+1) ∪ {s.last+2}
  let tt := rootFilteredLadder I t
  let ss := ladderAppend (ladderAppend s none) (some s.last)
  have hg1 := (ladderAppend_good_count s none hs (by simp)).1
  have hg := (ladderAppend_good_count _ (some s.last) hg1
    (by
        intro i hi
        have he : s.last=i := by simpa using hi
        change i < s.last+1
        omega)).1
  have hRoot (i : ℕ) (hi : i ∈ I) : i ≤ ss.last := by
    have hS : ss.last = s.last+2 := rfl
    rw [hS]
    simp [I] at hi
    omega
  have hr := rootFilteredLadder_run I ss t w hRoot hg h
  have hEq : rootFilteredLadder I ss = bflInitialHole s.last := by
    change LadderState.mk _ _ (forwardCoreTests ss I) = _
    rw [bflInitialHole_pretest s hs]
    rfl
  rw [hEq] at hr
  have hB' : (bflInitialHole s.last).last+w.length+1 ≤ B := hB
  have hA := restricted_roster_run_bounds (bflInitialHole s.last) tt w bflInitialHole_good hr
    (f ⟨0,by omega⟩) (f ⟨1,by omega⟩) g (fun u => initialHoleRoots u=f)
    dLo dHi cLo cHi B hB' H
  have hC := bflInitialHole_count_bounds hs.1 g f hf (by omega : s.last+2 ≤ B) H
  exact ⟨(Nat.mul_le_mul_right _ hC.1).trans hA.1,hA.2.trans (Nat.mul_le_mul_right _ hC.2)⟩


/-- General suffix count starting at a partially rooted tested core.
The rooted core contributes its actual count, and later vertices are
conditioned on each concrete core embedding, not an independent model. -/
theorem bfl_forward_from_root_core (I : Finset ℕ) (s t : LadderState) (w : List LadderLetter)
    (hs : LadderGood s) (h : ladderRun s w = some t) (hI : ∀ i∈I, i≤s.last)
    {N : ℕ} (a b : Fin N) (g : Graph) (Q : (Fin (s.last+1) → Fin N) → Prop)
    (dLo dHi cLo cHi B : ℕ) (hB : s.last+w.length+1 ≤ B)
    (H : BFLForwardHostBounds (N:=N) g dLo dHi cLo cHi) :
    let ss := rootFilteredLadder I s;
    let tt := rootFilteredLadder I t;
    let A := (restrictedRoster ss hs.1 N a b g Q).card;
    let Y := (restrictedRoster tt (ladderRun_good_count _ _ _ hs h).1.1 N a b g
      (fun u => Q (bflRestrict s t (by rw [(ladderRun_good_count _ _ _ hs h).2.1]; omega) u))).card;
    A*(w.map (choiceFactor (dLo-B) (cLo-B))).prod ≤ Y ∧
      Y ≤ A*(w.map (choiceFactor dHi cHi)).prod :=
  restricted_roster_run_bounds (rootFilteredLadder I s) (rootFilteredLadder I t) w
    (rootFilteredLadder_good I s hs) (rootFilteredLadder_run I s t w hI hs h)
    a b g Q dLo dHi cLo cHi B hB H

end JSP960.BookPrivateCavity


