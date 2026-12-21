module

public import RemovalTerminalLawEarlyTrackingBFLSignedCovariance
public import BookPrivateCavityBFLForwardInterior
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookPrivateCavity

set_option maxHeartbeats 1600000 in
/-- A full chronological fibre counts just those edges that touch a new vertex;
the old-edge tests are already certified by the fixed base copy. -/
theorem bflRole_interior_exact_roster
    (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (hl : s.last≤t.last) (N : ℕ) (a b : Fin N) (g : Graph)
    (f : Fin (s.last+1)→Fin N)
    (hf : f∈liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g)
    (hOld : ∀ e∈t.edges, e.2≤s.last → e∈s.edges) :
    ((liveRootedExtensions (bflEmbeddingRoster t ht.1 N a b) (bflTestEdges t) g).filter
        fun u => bflRestrict s t hl u=f) =
      restrictedRoster (restrictLadderTests s.last t) ht.1 N a b g
        (fun u => bflRestrict s t hl u=f) := by
  classical
  have hF := (bflRootedCopies_mem_iff s hs.1 N a b g f).mp hf
  ext u
  let A := ladderLiveRoster (restrictLadderTests s.last t) ht.1 N a b g
  let p (z : Fin (t.last+1) → Fin N) := bflRestrict s t hl z = f
  have hM : u ∈ restrictedRoster (restrictLadderTests s.last t) ht.1 N a b g p ↔ u ∈ A ∧ p u := by
    unfold restrictedRoster
    exact @Finset.mem_filter (Fin (t.last+1) → Fin N) p (fun z => Classical.propDecidable (p z)) A u
  have hBase := bflRootedCopies_mem_iff (restrictLadderTests s.last t) ht.1 N a b g u
  change u ∈ A ↔ _ at hBase
  refine Iff.trans ?_ hM.symm
  rw [hBase]
  simp only [Finset.mem_filter,bflRootedCopies_mem_iff,p]
  constructor
  · rintro ⟨⟨hin,ha,hb,hg⟩,hEq⟩
    exact ⟨⟨hin,ha,hb,fun e he => hg e (Finset.mem_filter.mp he).1⟩,hEq⟩
  · rintro ⟨⟨hin,ha,hb,hg⟩,hEq⟩
    refine ⟨⟨hin,ha,hb,?_⟩,hEq⟩
    intro e he
    by_cases h : s.last<e.2
    · exact hg e (Finset.mem_filter.mpr ⟨he,h⟩)
    · have h₂ : e.2≤s.last := Nat.le_of_not_gt h
      have h₁ := ((ht.2.1 e he).1.le.trans h₂)
      have hz := hF.2.2.2 e (hOld e he h₂)
      rw [←hEq,bflVertex_restrict_eq s t hl u e.1 h₁,
        bflVertex_restrict_eq s t hl u e.2 h₂] at hz
      exact hz

theorem bflRole_step_is_append (s t : LadderState) (c : LadderLetter)
    (h : ladderStep s c = some t) : ∃ v, t=ladderAppend s v := by
  cases c with
  | one => exact ⟨some (s.last-1), (Option.some.inj h).symm⟩
  | escape => exact ⟨none,(Option.some.inj h).symm⟩
  | zero =>
    by_cases hL : 3≤s.last
    · cases hO : s.other with
      | none => simp [ladderStep,hL,hO] at h
      | some x => exact ⟨some x, by simpa [ladderStep,hL,hO,eq_comm] using h⟩
    · simp [ladderStep,hL] at h

theorem bflRole_append_old (s : LadderState) (v : Option ℕ) (e : Edge)
    (h : e.2≤s.last) : e∈(ladderAppend s v).edges ↔ e∈s.edges := by
  have hx (x : ℕ) : e≠(x,s.last+1) := by intro he; rw [he] at h; simp at h
  cases v <;> simp [ladderAppend,hx]

theorem bflRole_run_old (s t : LadderState) (hs : LadderGood s) (w : List LadderLetter)
    (hr : ladderRun s w = some t) (e : Edge) (he : e.2≤s.last) :
    e∈t.edges ↔ e∈s.edges := by
  induction w generalizing s with
  | nil => have ht : s=t := Option.some.inj hr; subst t; rfl
  | cons c w ih =>
    cases hC : ladderStep s c with
    | none => simp [ladderRun,hC] at hr
    | some u =>
      have hR : ladderRun u w=some t := by simpa [ladderRun,hC] using hr
      have hu := ladderStep_good_count s u c hs hC
      have hx := ih u hu.1 hR (by omega)
      obtain ⟨v,rfl⟩ := bflRole_step_is_append s u c hC
      exact hx.trans (bflRole_append_old s v e he)

set_option maxHeartbeats 1800000 in
theorem bflRole_interior_fiber_bounds (s t : LadderState) (w : List LadderLetter)
    (hs : LadderGood s) (h : ladderRun s w=some t)
    {N : ℕ} (a b : Fin N) (g : Graph) (f : Fin (s.last+1)→Fin N)
    (hf : f∈liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g)
    (dLo dHi cLo cHi B : ℕ) (hB : s.last+w.length+1≤B)
    (H : BFLForwardHostBounds (N:=N) g dLo dHi cLo cHi) :
    let ht := (ladderRun_good_count s t w hs h).1
    let hl : s.last≤t.last := by rw [(ladderRun_good_count s t w hs h).2.1]; omega
    let Y := bflPrefixFiberCount s t ht hl N a b g f
    ((w.map (choiceFactor (dLo-B) (cLo-B))).prod:ℝ)≤Y ∧
      Y≤((w.map (choiceFactor dHi cHi)).prod:ℝ) := by
  classical
  let ht := (ladderRun_good_count s t w hs h).1
  let hl : s.last≤t.last := by rw [(ladderRun_good_count s t w hs h).2.1]; omega
  obtain ⟨hin,ha,hb,_⟩ := (bflRootedCopies_mem_iff s hs.1 N a b g f).mp hf
  have hRoster := bflRole_interior_exact_roster s t hs ht hl N a b g f hf
    (fun e he hle => (bflRole_run_old s t hs w h e hle).mp he)
  have hBounds := bfl_interior_forward_count s t w hs h g f hin dLo dHi cLo cHi B hB H
  dsimp only at hBounds
  rw [ha,hb] at hBounds
  dsimp only [bflPrefixFiberCount]
  rw [hRoster]
  exact ⟨by exact_mod_cast hBounds.2.1,by exact_mod_cast hBounds.2.2⟩

end JSP960.RemovalTerminalLaw
