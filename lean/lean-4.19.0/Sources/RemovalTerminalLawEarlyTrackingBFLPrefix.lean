module

public import RemovalTerminalLawEarlyTrackingBFLCopies
public import RemovalTerminalLawEarlyTrackingArmFibers
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess
open scoped BigOperators

theorem ladderStep_edges_mono (s t : LadderState) (c : LadderLetter)
    (h : ladderStep s c=some t) : s.edges⊆t.edges := by
  have hA (v : Option ℕ) : s.edges⊆(ladderAppend s v).edges := by
    intro ed he
    cases v with
    | none => exact Finset.mem_insert_of_mem he
    | some x => exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)
  cases c with
  | escape =>
    simp only [ladderStep,Option.some.injEq] at h
    subst t
    exact hA none
  | one =>
    simp only [ladderStep,Option.some.injEq] at h
    subst t
    exact hA (some _)
  | zero =>
    simp only [ladderStep] at h
    split at h
    · cases hs' : s.other with
      | none => simp [hs'] at h
      | some x =>
        rw [hs'] at h
        change some (ladderAppend s (some x))=some t at h
        simp only [Option.some.injEq] at h
        subst t
        exact hA (some x)
    · simp at h

theorem ladderRun_edges_mono (s t : LadderState) (w : List LadderLetter)
    (h : ladderRun s w=some t) : s.edges⊆t.edges := by
  induction w generalizing s with
  | nil => simp [ladderRun] at h; subst t; exact Finset.Subset.rfl
  | cons c w ih =>
    cases hu : ladderStep s c with
    | none => simp [ladderRun,hu] at h
    | some u =>
      exact (ladderStep_edges_mono s u c hu).trans (ih u (by simpa [ladderRun,hu] using h))

def bflRestrict (s t : LadderState) (h : s.last≤t.last) {N : ℕ}
    (f : Fin (t.last+1)→Fin N) : Fin (s.last+1)→Fin N :=
  fun i => f (Fin.castLE (by omega) i)

theorem bflVertex_restrict_eq (s t : LadderState) (h : s.last≤t.last) {N : ℕ}
    (f : Fin (t.last+1)→Fin N) (i : ℕ) (hi : i≤s.last) :
    bflVertex s (bflRestrict s t h f) i=bflVertex t f i := by
  unfold bflVertex
  rw [dite_eq_left (by omega : i<s.last+1),dite_eq_left (by omega : i<t.last+1)]
  rfl

/-- The actual live-copy restriction; the root labels and tested-edge
images are unchanged. This is not an independence claim about the
number of fibers above the resulting partial embedding. -/
theorem bflLiveCopy_restrict (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (hl : s.last≤t.last) (hsub : s.edges⊆t.edges)
    (N : ℕ) (a b : Fin N) (g : Graph) (f : Fin (t.last+1)→Fin N)
    (hf : f∈liveRootedExtensions (bflEmbeddingRoster t ht.1 N a b) (bflTestEdges t) g) :
    bflRestrict s t hl f∈
      liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g := by
  obtain ⟨hin,ha,hb,hed⟩ := (bflRootedCopies_mem_iff t ht.1 N a b g f).mp hf
  apply (bflRootedCopies_mem_iff s hs.1 N a b g _).mpr
  refine ⟨?_,?_,?_,?_⟩
  · intro x y h
    have hh := hin h
    exact Fin.ext (congrArg (fun z : Fin (t.last+1) => z.val) hh)
  · exact ha
  · exact hb
  · intro ed he
    have h1 := (hs.2.1 ed he).1.le.trans (hs.2.1 ed he).2
    have h2 := (hs.2.1 ed he).2
    rw [bflVertex_restrict_eq s t hl f ed.1 h1,bflVertex_restrict_eq s t hl f ed.2 h2]
    exact hed ed (hsub he)

/-- Actual completion counts by prefix fibers; arbitrary signed weights
on the prefix can be pulled through without discarding higher-order
dependence on the prefix graph. -/
theorem bflPrefixWeightedFiber (s t : LadderState) (hs : LadderGood s) (ht : LadderGood t)
    (hl : s.last≤t.last) (hsub : s.edges⊆t.edges)
    (N : ℕ) (a b : Fin N) (g : Graph)
    (w : (Fin (s.last+1)→Fin N)→ℝ) (q : ℝ) :
    let B := liveRootedExtensions (bflEmbeddingRoster s hs.1 N a b) (bflTestEdges s) g;
    let W := liveRootedExtensions (bflEmbeddingRoster t ht.1 N a b) (bflTestEdges t) g;
    (∑ f ∈ W, w (bflRestrict s t hl f))-q*(∑ f ∈ B,w f) =
      ∑ f ∈ B, ((((W.filter (fun v => bflRestrict s t hl v=f)).card:ℝ)-q)*w f) := by
  exact rooted_fiber_weight_identity _ _ _ (fun f hf => bflLiveCopy_restrict s t hs ht hl hsub N a b g f hf) w q

end JSP960.RemovalTerminalLaw
