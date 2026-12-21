module

public import BookPrivateCavityBFLForwardAnchored
public import BookPrivateCavityBFLForwardSideBalance
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess

def restrictLadderTests (b : ℕ) (s : LadderState) : LadderState :=
  { s with edges := s.edges.filter (fun e => b < e.2) }

theorem restrictLadderTests_good (b : ℕ) (s : LadderState) (hs : LadderGood s) :
    LadderGood (restrictLadderTests b s) := by
  refine ⟨hs.1,?_,hs.2.2⟩
  intro e he
  exact hs.2.1 e (Finset.mem_filter.mp he).1

theorem restrictLadderTests_append (b : ℕ) (s : LadderState) (v : Option ℕ)
    (hb : b ≤ s.last) :
    restrictLadderTests b (ladderAppend s v) = ladderAppend (restrictLadderTests b s) v := by
  have h : b < s.last+1 := by omega
  cases v <;> simp [restrictLadderTests,ladderAppend,Finset.filter_insert,h]

theorem restrictLadderTests_step (b : ℕ) (s t : LadderState) (c : LadderLetter)
    (hb : b ≤ s.last) (h : ladderStep s c = some t) :
    ladderStep (restrictLadderTests b s) c = some (restrictLadderTests b t) := by
  cases c with
  | escape =>
    simp only [ladderStep,Option.some.injEq] at h
    subst t
    simp only [ladderStep,restrictLadderTests_append b s none hb]
  | one =>
    simp only [ladderStep,Option.some.injEq] at h
    subst t
    change some (ladderAppend (restrictLadderTests b s) (some (s.last-1))) = _
    rw [restrictLadderTests_append b s _ hb]
  | zero =>
    by_cases hS : 3 ≤ s.last
    · simp only [ladderStep,hS,ite_true] at h
      change (if 3 ≤ s.last then
        s.other.map (fun x => ladderAppend (restrictLadderTests b s) (some x)) else none) = _
      rw [ite_eq_left hS]
      cases ho : s.other with
      | none => simp [ho] at h
      | some x =>
        rw [ho] at h
        change some (ladderAppend s (some x)) = some t at h
        simp only [Option.some.injEq] at h
        subst t
        simp [restrictLadderTests_append b s _ hb]
    · simp [ladderStep,hS] at h

theorem restrictLadderTests_run (b : ℕ) (s t : LadderState) (w : List LadderLetter)
    (hb : b ≤ s.last) (hs : LadderGood s) (h : ladderRun s w = some t) :
    ladderRun (restrictLadderTests b s) w = some (restrictLadderTests b t) := by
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
      have hu' := restrictLadderTests_step b s u c hb hu
      rw [ladderRun,hu']
      exact ih u (by omega) hg.1 (by simpa [ladderRun,hu] using h)

theorem restrictLadderTests_self_edges (s : LadderState) (hs : LadderGood s) :
    (restrictLadderTests s.last s).edges = ∅ := by
  ext e
  constructor
  · intro he
    exact (not_lt_of_ge (hs.2.1 e (Finset.mem_filter.mp he).1).2 (Finset.mem_filter.mp he).2).elim
  · simp

theorem restrictLadderTests_forwardTests (b : ℕ) (t : LadderState) (ht : LadderGood t) :
    (restrictLadderTests b t).edges = forwardCoreTests t (Finset.range (b+1)) := by
  ext e
  simp only [restrictLadderTests,forwardCoreTests,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨he,h⟩
    exact ⟨he,fun hh => by omega⟩
  · rintro ⟨he,h⟩
    have hSort := (ht.2.1 e he).1
    exact ⟨he,by by_contra! hle; exact h ⟨by omega,by omega⟩⟩

theorem fixed_prefix_empty_tests_roster_card (s : LadderState) (hs : LadderGood s)
    {N : ℕ} (g : Graph) (f : Fin (s.last+1) → Fin N) (hf : Function.Injective f) :
    let ss := restrictLadderTests s.last s;
    (restrictedRoster ss hs.1 N (f ⟨0,by omega⟩) (f ⟨1,by have := hs.1; omega⟩) g
      (fun u => u=f)).card = 1 := by
  classical
  let ss := restrictLadderTests s.last s
  let a := f (⟨0,by omega⟩ : Fin (s.last+1))
  let b := f (⟨1,by have := hs.1; omega⟩ : Fin (s.last+1))
  have hR : restrictedRoster ss hs.1 N a b g (fun u => u=f) = {f} := by
    ext z
    simp only [restrictedRoster,Finset.mem_filter]
    constructor
    · intro hz
      exact (Finset.mem_singleton (a := (show Fin (ss.last+1) → Fin N from f)) (b := z)).mpr hz.2
    · intro he
      have he' : z = f :=
        (Finset.mem_singleton (a := (show Fin (ss.last+1) → Fin N from f)) (b := z)).mp he
      subst z
      refine ⟨(bflRootedCopies_mem_iff ss hs.1 N a b g f).mpr ⟨hf,rfl,rfl,?_⟩,rfl⟩
      intro e he
      have hE := restrictLadderTests_self_edges s hs
      change e ∈ (restrictLadderTests s.last s).edges at he
      rw [hE] at he
      simp at he
  change (restrictedRoster ss hs.1 N a b g _).card = 1
  rw [hR]
  exact Finset.card_singleton (show Fin (ss.last+1) → Fin N from f)


/-- Actual Cor. 4.12 interior count for a pinned injective root mapping;
no tested edge is imposed between already anchored vertices. -/
theorem bfl_interior_forward_count (s t : LadderState) (w : List LadderLetter)
    (hs : LadderGood s) (h : ladderRun s w = some t)
    {N : ℕ} (g : Graph) (f : Fin (s.last+1) → Fin N) (hf : Function.Injective f)
    (dLo dHi cLo cHi B : ℕ) (hB : s.last+w.length+1 ≤ B)
    (H : BFLForwardHostBounds (N:=N) g dLo dHi cLo cHi) :
    let tt := restrictLadderTests s.last t;
    let R := restrictedRoster tt (ladderRun_good_count _ _ _ hs h).1.1 N
      (f ⟨0,by omega⟩) (f ⟨1,by have := hs.1; omega⟩) g
      (fun u => bflRestrict s t (by rw [(ladderRun_good_count _ _ _ hs h).2.1]; omega) u=f);
    tt.edges = forwardCoreTests t (Finset.range (s.last+1)) ∧
    (w.map (choiceFactor (dLo-B) (cLo-B))).prod ≤ R.card ∧
      R.card ≤ (w.map (choiceFactor dHi cHi)).prod := by
  let ss := restrictLadderTests s.last s
  let tt := restrictLadderTests s.last t
  have hr : ladderRun ss w = some tt := restrictLadderTests_run s.last s t w le_rfl hs h
  have hS := restrictLadderTests_good s.last s hs
  have hT := (ladderRun_good_count _ _ _ hs h).1
  let a := f (⟨0,by omega⟩ : Fin (s.last+1))
  let b := f (⟨1,by have := hs.1; omega⟩ : Fin (s.last+1))
  have hC := restricted_roster_run_bounds ss tt w hS hr a b g (fun u => u=f)
    dLo dHi cLo cHi B hB H
  dsimp only at hC
  rw [fixed_prefix_empty_tests_roster_card s hs g f hf,one_mul,one_mul] at hC
  exact ⟨restrictLadderTests_forwardTests _ _ hT,hC⟩

end JSP960.BookPrivateCavity


