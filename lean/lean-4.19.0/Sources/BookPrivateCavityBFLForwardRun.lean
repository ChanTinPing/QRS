module

public import BookPrivateCavityBFLForwardFanCore
public import RemovalTerminalLawEarlyTrackingBFLParents
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators

/-- Actual zero-tail geometry after a hub has become the older
predecessor. Every subsequent vertex acquires exactly its path edge and
its hub spoke, regardless of the ladder preceding the fixed hub. -/
theorem ladder_zero_tail_edges (s t : LadderState) (x n : ℕ)
    (hs : LadderGood s) (hl : 3 ≤ s.last) (hx : s.other = some x)
    (h : ladderRun s (List.replicate n .zero) = some t) :
    t.last = s.last+n ∧
    ∀ e : Edge, e ∈ t.edges ↔ e ∈ s.edges ∨
      (s.last < e.2 ∧ e.2 ≤ s.last+n ∧ (e.1=e.2-1 ∨ e.1=x)) := by
  induction n generalizing s with
  | zero =>
    simp only [List.replicate_zero,ladderRun,Option.some.injEq] at h
    subst t
    refine ⟨by simp,?_⟩
    intro e
    constructor
    · exact Or.inl
    · rintro (h | ⟨h1,h2,_⟩)
      · exact h
      · omega
  | succ n ih =>
    let u := ladderAppend s (some x)
    have hu : ladderStep s .zero = some u := by simp [ladderStep,hl,hx,u]
    have hr : ladderRun u (List.replicate n .zero) = some t := by
      simpa [List.replicate_succ,ladderRun,hu] using h
    have hUg := (ladderStep_good_count s u .zero hs hu).1
    have hUl : u.last = s.last+1 := rfl
    have hUo : u.other = some x := rfl
    obtain ⟨ht,hEdge⟩ := ih u hUg (by omega) hUo hr
    refine ⟨by omega,fun e => ?_⟩
    rw [hEdge e,hUl]
    change (e ∈ insert (x,s.last+1) (insert (s.last,s.last+1) s.edges) ∨ _) ↔ _
    simp only [Finset.mem_insert]
    constructor
    · rintro ((rfl|rfl|he) | ⟨h₁,h₂,h₃⟩)
      · right; refine ⟨by omega,by omega,Or.inr rfl⟩
      · right; refine ⟨by omega,by omega,Or.inl (by omega)⟩
      · exact Or.inl he
      · right; exact ⟨by omega,by omega,h₃⟩
    · rintro (he | ⟨h₁,h₂,h₃⟩)
      · exact Or.inl (Or.inr (Or.inr he))
      · by_cases hh : e.2 = s.last+1
        · left
          rcases h₃ with hf|hf
          · right; left
            exact Prod.ext (by omega) hh
          · left
            exact Prod.ext hf hh
        · right
          exact ⟨by omega,by omega,h₃⟩

theorem ladder_one_zero_tail_edges (s t : LadderState) (n : ℕ)
    (hs : LadderGood s) (hl : 2 ≤ s.last)
    (h : ladderRun s (.one :: List.replicate n .zero) = some t) :
    t.last = s.last+n+1 ∧
    ∀ e : Edge, e ∈ t.edges ↔ e ∈ s.edges ∨
      (s.last < e.2 ∧ e.2 ≤ s.last+n+1 ∧ (e.1=e.2-1 ∨ e.1=s.last-1)) := by
  let u := ladderAppend s (some (s.last-1))
  have hu : ladderStep s .one = some u := rfl
  have hr : ladderRun u (List.replicate n .zero) = some t := by
    simpa [ladderRun,hu] using h
  have hUg := (ladderStep_good_count s u .one hs hu).1
  have hUl : u.last = s.last+1 := rfl
  have hUo : u.other = some (s.last-1) := rfl
  obtain ⟨ht,hEdge⟩ := ladder_zero_tail_edges u t (s.last-1) n hUg (by omega) hUo hr
  refine ⟨by omega,fun e => ?_⟩
  rw [hEdge e,hUl]
  change (e ∈ insert (s.last-1,s.last+1) (insert (s.last,s.last+1) s.edges) ∨ _) ↔ _
  simp only [Finset.mem_insert]
  constructor
  · rintro ((rfl|rfl|he) | ⟨h₁,h₂,h₃⟩)
    · right; refine ⟨by omega,by omega,Or.inr rfl⟩
    · right; refine ⟨by omega,by omega,Or.inl (by omega)⟩
    · exact Or.inl he
    · right; exact ⟨by omega,by omega,h₃⟩
  · rintro (he | ⟨h₁,h₂,h₃⟩)
    · exact Or.inl (Or.inr (Or.inr he))
    · by_cases hh : e.2 = s.last+1
      · left
        rcases h₃ with hf|hf
        · right; left
          exact Prod.ext (by omega) hh
        · left
          exact Prod.ext hf hh
      · right
        exact ⟨by omega,by omega,h₃⟩

end JSP960.BookPrivateCavity

