module

public import BookPrivateCavityBFLForwardFiber
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess

noncomputable def bflHostNeighbors {N : ℕ} (g : Graph) (u : Fin N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun y => canonicalEdge u.val y.val ∈ g)

theorem ladderForwardCandidates_none (s : LadderState) {N : ℕ}
    (g : Graph) (f : Fin (s.last+1) → Fin N) :
    ladderForwardCandidates s none g f = bflHostNeighbors g (f (Fin.last s.last)) := by
  classical
  ext y
  simp [ladderForwardCandidates,bflHostNeighbors,bflVertex, Fin.last]

theorem ladderForwardCandidates_some (s : LadderState) {N : ℕ}
    (g : Graph) (f : Fin (s.last+1) → Fin N) (x : ℕ) (hx : x < s.last) :
    ladderForwardCandidates s (some x) g f =
      bflHostNeighbors g (f (Fin.last s.last)) ∩ bflHostNeighbors g (f ⟨x,by omega⟩) := by
  classical
  ext y
  have h : x ≤ s.last := hx.le
  simp [ladderForwardCandidates,bflHostNeighbors,bflVertex,Fin.last,h]

structure BFLForwardHostBounds {N : ℕ} (g : Graph) (dLo dHi cLo cHi : ℕ) : Prop where
  degree : ∀ u : Fin N, dLo ≤ (bflHostNeighbors g u).card ∧ (bflHostNeighbors g u).card ≤ dHi
  codegree : ∀ u v : Fin N, u ≠ v →
    cLo ≤ (bflHostNeighbors g u ∩ bflHostNeighbors g v).card ∧
    (bflHostNeighbors g u ∩ bflHostNeighbors g v).card ≤ cHi

theorem BFLForwardHostBounds.candidates {N : ℕ} {g : Graph} {dLo dHi cLo cHi : ℕ}
    (H : BFLForwardHostBounds (N:=N) g dLo dHi cLo cHi)
    (s : LadderState) (v : Option ℕ) (f : Fin (s.last+1) → Fin N)
    (hv : ∀ x∈v,x<s.last) (hf : Function.Injective f) :
    (if v.isSome then cLo else dLo) ≤ (ladderForwardCandidates s v g f).card ∧
    (ladderForwardCandidates s v g f).card ≤ (if v.isSome then cHi else dHi) := by
  cases v with
  | none => simpa [ladderForwardCandidates_none] using H.degree (f (Fin.last s.last))
  | some x =>
    have hx : x < s.last := hv x (by simp)
    have hne : f (Fin.last s.last) ≠ f ⟨x,by omega⟩ := by
      intro eq
      have h := congrArg Fin.val (hf eq)
      simp at h
      omega
    simpa [ladderForwardCandidates_some s g f x hx] using H.codegree _ _ hne

theorem ladderAppend_host_roster_bounds (s : LadderState) (v : Option ℕ)
    (hs : LadderGood s) (hv : ∀ x ∈ v, x < s.last)
    {N : ℕ} (a b : Fin N) (g : Graph) (dLo dHi cLo cHi B : ℕ)
    (hB : s.last+1 ≤ B)
    (H : BFLForwardHostBounds (N:=N) g dLo dHi cLo cHi) :
    let M := (ladderLiveRoster s hs.1 N a b g).card
    let M' := (ladderLiveRoster (ladderAppend s v)
      (by have := hs.1; change 1≤s.last+1; omega) N a b g).card
    M * ((if v.isSome then cLo else dLo)-B) ≤ M' ∧
      M' ≤ M * (if v.isSome then cHi else dHi) := by
  dsimp
  have hh := ladderAppend_roster_mul_bounds s v hs hv N a b g
    (if v.isSome then cLo else dLo) (if v.isSome then cHi else dHi)
    (fun f hf => H.candidates s v f hv ((bflRootedCopies_mem_iff _ hs.1 N a b g f).mp hf).1)
  exact ⟨(Nat.mul_le_mul_left _ (Nat.sub_le_sub_left hB _)).trans hh.1, hh.2⟩

abbrev choiceFactor (d c : ℕ) : LadderLetter → ℕ
  | .escape => d
  | .one | .zero => c

theorem ladderStep_host_roster_bounds (s t : LadderState) (c : LadderLetter)
    (hs : LadderGood s) (h : ladderStep s c = some t)
    {N : ℕ} (a b : Fin N) (g : Graph) (dLo dHi cLo cHi B : ℕ)
    (hB : s.last+1 ≤ B)
    (H : BFLForwardHostBounds (N:=N) g dLo dHi cLo cHi) :
    let M := (ladderLiveRoster s hs.1 N a b g).card
    let M' := (ladderLiveRoster t (ladderStep_good_count _ _ _ hs h).1.1 N a b g).card
    M * choiceFactor (dLo-B) (cLo-B) c ≤ M' ∧
      M' ≤ M * choiceFactor dHi cHi c := by
  have hShape : ∃ v : Option ℕ, (∀ x∈v,x<s.last) ∧ t = ladderAppend s v ∧
      (if v.isSome then cLo else dLo) - B = choiceFactor (dLo-B) (cLo-B) c ∧
      (if v.isSome then cHi else dHi) = choiceFactor dHi cHi c := by
    cases c with
    | escape =>
      simp only [ladderStep,Option.some.injEq] at h
      subst t
      exact ⟨none,by simp,rfl,rfl,rfl⟩
    | one =>
      simp only [ladderStep,Option.some.injEq] at h
      subst t
      refine ⟨some (s.last-1),?_,rfl,rfl,rfl⟩
      intro x hx
      have hxe : s.last-1=x := by simpa using hx
      have hpos := hs.1
      omega
    | zero =>
      simp only [ladderStep] at h
      split at h
      · cases ho : s.other with
        | none => simp [ho] at h
        | some x =>
          rw [ho] at h
          change some (ladderAppend s (some x)) = some t at h
          simp only [Option.some.injEq] at h
          subst t
          exact ⟨some x,(fun y hy => hs.2.2 y (by rwa [ho])),rfl,rfl,rfl⟩
      · simp at h
  obtain ⟨v,hv,he,hl,hh⟩ := hShape
  subst t
  dsimp
  rw [← hl,← hh]
  exact ladderAppend_host_roster_bounds s v hs hv a b g dLo dHi cLo cHi B hB H

/-- Full chronological count, paying for possible reuse of old labels at
each row only. Uses the same true host graph throughout the run. -/
theorem ladderRun_host_roster_bounds (s t : LadderState) (w : List LadderLetter)
    (hs : LadderGood s) (h : ladderRun s w = some t)
    {N : ℕ} (a b : Fin N) (g : Graph) (dLo dHi cLo cHi B : ℕ)
    (hB : s.last + w.length + 1 ≤ B)
    (H : BFLForwardHostBounds (N:=N) g dLo dHi cLo cHi) :
    let M := (ladderLiveRoster s hs.1 N a b g).card
    let M' := (ladderLiveRoster t (ladderRun_good_count _ _ _ hs h).1.1 N a b g).card
    M * (w.map (choiceFactor (dLo-B) (cLo-B))).prod ≤ M' ∧
      M' ≤ M * (w.map (choiceFactor dHi cHi)).prod := by
  dsimp
  induction w generalizing s with
  | nil =>
    simp only [ladderRun,Option.some.injEq] at h
    subst t
    simp
  | cons c w ih =>
    cases he : ladderStep s c with
    | none => simp [ladderRun,he] at h
    | some u =>
      have hu := ladderStep_good_count s u c hs he
      have hBu : u.last+w.length+1 ≤ B := by simp only [List.length_cons] at hB; omega
      have hBs : s.last+1 ≤ B := by omega
      have hstep := ladderStep_host_roster_bounds s u c hs he a b g dLo dHi cLo cHi B hBs H
      have hrun := ih u hu.1 (by simpa [ladderRun,he] using h) hBu
      simp only [List.map_cons,List.prod_cons,← Nat.mul_assoc]
      exact ⟨(Nat.mul_le_mul_right _ hstep.1).trans hrun.1,
        hrun.2.trans (Nat.mul_le_mul_right _ hstep.2)⟩

end JSP960.BookPrivateCavity


