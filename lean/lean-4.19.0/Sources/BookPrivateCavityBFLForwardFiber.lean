module

public import BookPrivateCavityBFLForwardCopies
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators

noncomputable def ladderLiveRoster (s : LadderState) (h : 1≤s.last) (N : ℕ)
    (a b : Fin N) (g : Graph) : Finset (Fin (s.last+1) → Fin N) :=
  liveRootedExtensions (bflEmbeddingRoster s h N a b) (bflTestEdges s) g

noncomputable def ladderAppendFiber (s : LadderState) (v : Option ℕ)
    (h : 1≤s.last) (N : ℕ) (a b : Fin N) (g : Graph)
    (f : Fin (s.last+1) → Fin N) : Finset (Fin (s.last+1+1) → Fin N) := by
  classical
  exact (ladderLiveRoster (ladderAppend s v)
    (by change 1≤s.last+1; omega) N a b g).filter (fun u => Fin.init u = f)

noncomputable def ladderAppendFiberEquiv (s : LadderState) (v : Option ℕ)
    (hs : LadderGood s) (hv : ∀ x ∈ v, x < s.last)
    (N : ℕ) (a b : Fin N) (g : Graph) (f : Fin (s.last+1) → Fin N)
    (hf : f ∈ ladderLiveRoster s hs.1 N a b g) :
    {u // u ∈ ladderAppendFiber s v hs.1 N a b g f} ≃
       {y // y ∈ forwardCandidates f (ladderForwardCandidates s v g f)} := by
  classical
  have hfi := ((bflRootedCopies_mem_iff s hs.1 N a b g f).mp hf).1
  refine (Equiv.subtypeEquivRight (fun u => ?_)).trans
    (forwardExtensionEquiv f hfi (ladderForwardCandidates s v g f)).symm
  let A : Finset (Fin (s.last+1+1) → Fin N) :=
    ladderLiveRoster (ladderAppend s v) (by have := hs.1; change 1≤s.last+1; omega) N a b g
  let p (w : Fin (s.last+1+1) → Fin N) := Fin.init w = f
  change u ∈ A.filter p ↔ _
  refine (Finset.mem_filter (s := A) (p := p) (a := u)).trans ?_
  constructor
  · rintro ⟨h,hU⟩
    exact (ladderAppend_fiber_iff s v hs hv N a b g f hf u hU).mp h
  · intro h
    exact ⟨(ladderAppend_fiber_iff s v hs hv N a b g f hf u h.1).mpr h,h.1⟩

theorem ladderAppendFiber_card (s : LadderState) (v : Option ℕ)
    (hs : LadderGood s) (hv : ∀ x ∈ v, x < s.last)
    (N : ℕ) (a b : Fin N) (g : Graph) (f : Fin (s.last+1) → Fin N)
    (hf : f ∈ ladderLiveRoster s hs.1 N a b g) :
    (ladderAppendFiber s v hs.1 N a b g f).card =
      (forwardCandidates f (ladderForwardCandidates s v g f)).card := by
  classical
  simpa only [Fintype.card_coe] using Fintype.card_congr
    (ladderAppendFiberEquiv s v hs hv N a b g f hf)

theorem ladderAppend_roster_fiber_sum (s : LadderState) (v : Option ℕ)
    (hs : LadderGood s) (hv : ∀ x ∈ v, x < s.last)
    (N : ℕ) (a b : Fin N) (g : Graph) :
    (ladderLiveRoster (ladderAppend s v) (by have := hs.1; change 1≤s.last+1; omega) N a b g).card =
      ∑ f ∈ ladderLiveRoster s hs.1 N a b g, (ladderAppendFiber s v hs.1 N a b g f).card := by
  classical
  let t := ladderAppend s v
  have ht := (ladderAppend_good_count s v hs hv).1
  have hsub : s.edges ⊆ t.edges := by
    intro e he
    cases v <;> simp [t,ladderAppend,he]
  have hl : s.last ≤ t.last := Nat.le_succ _

  apply Finset.card_eq_sum_card_fiberwise
  intro u hu

  exact bflLiveCopy_restrict s t hs ht hl hsub N a b g u hu

/-- Uniform degree/codegree intervals survive injectivity by at most the
number of old labels, then multiply exactly by the old live count. -/
theorem ladderAppend_roster_mul_bounds (s : LadderState) (v : Option ℕ)
    (hs : LadderGood s) (hv : ∀ x ∈ v, x < s.last)
    (N : ℕ) (a b : Fin N) (g : Graph) (l h : ℕ)
    (hCounts : ∀ f ∈ ladderLiveRoster s hs.1 N a b g,
       l ≤ (ladderForwardCandidates s v g f).card ∧
       (ladderForwardCandidates s v g f).card ≤ h) :
    let M := (ladderLiveRoster s hs.1 N a b g).card
    let M' := (ladderLiveRoster (ladderAppend s v)
      (by have := hs.1; change 1≤s.last+1; omega) N a b g).card
    M * (l-(s.last+1)) ≤ M' ∧ M' ≤ M*h := by
  classical
  dsimp
  rw [ladderAppend_roster_fiber_sum s v hs hv N a b g]
  constructor
  · rw [show (ladderLiveRoster s hs.1 N a b g).card * (l-(s.last+1)) =
      ∑ _ ∈ ladderLiveRoster s hs.1 N a b g, (l-(s.last+1)) by simp]
    apply Finset.sum_le_sum
    intro f hf
    rw [ladderAppendFiber_card s v hs hv N a b g f hf]
    exact (Nat.sub_le_sub_right (hCounts f hf).1 _).trans
      (forwardCandidates_card f (ladderForwardCandidates s v g f)).1
  · rw [show (ladderLiveRoster s hs.1 N a b g).card * h =
      ∑ _ ∈ ladderLiveRoster s hs.1 N a b g, h by simp]
    apply Finset.sum_le_sum
    intro f hf
    rw [ladderAppendFiber_card s v hs hv N a b g f hf]
    exact (forwardCandidates_card f (ladderForwardCandidates s v g f)).2.trans
      (hCounts f hf).2

end JSP960.BookPrivateCavity

