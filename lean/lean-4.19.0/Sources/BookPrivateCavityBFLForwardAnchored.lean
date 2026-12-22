module

public import BookPrivateCavityBFLForwardActualGuard
@[expose] public section

namespace JSP960.BookPrivateCavity
open JSP960.RemovalTerminalLaw JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators

noncomputable def restrictedRoster (s : LadderState) (hs : 1≤s.last) (N : ℕ)
    (a b : Fin N) (g : Graph) (Q : (Fin (s.last+1) → Fin N) → Prop) :
    Finset (Fin (s.last+1) → Fin N) := by
  classical
  exact (ladderLiveRoster s hs N a b g).filter Q

theorem restricted_roster_append_counts (s : LadderState) (v : Option ℕ)
    (hs : LadderGood s) (hv : ∀ x∈v,x<s.last) {N : ℕ}
    (a b : Fin N) (g : Graph) (Q : (Fin (s.last+1) → Fin N) → Prop) :
    (restrictedRoster (ladderAppend s v) (by have := hs.1; change 1≤s.last+1; omega)
      N a b g (fun u => Q (Fin.init u))).card =
      ∑ f ∈ restrictedRoster s hs.1 N a b g Q, (ladderAppendFiber s v hs.1 N a b g f).card := by
  classical
  let t := ladderAppend s v
  have ht := (ladderAppend_good_count s v hs hv).1
  let W := ladderLiveRoster t ht.1 N a b g
  let B := restrictedRoster s hs.1 N a b g Q
  let W' := restrictedRoster t ht.1 N a b g (fun u => Q (Fin.init u))
  have hsub : s.edges ⊆ t.edges := by
    intro e he
    cases v <;> simp [t,ladderAppend,he]
  have hl : s.last ≤ t.last := Nat.le_succ _
  have hP (u : Fin (t.last+1) → Fin N) : bflRestrict s t hl u = Fin.init u := rfl
  change W'.card = ∑ f ∈ B, _
  rw [Finset.card_eq_sum_card_fiberwise (f:=fun u => Fin.init u) (t:=B) (s:=W')
    (by
      intro u hu
      obtain ⟨hL,hQ⟩ := (Finset.mem_filter (s := W) (p := fun u => Q (Fin.init u))).mp hu
      apply (Finset.mem_filter (s := ladderLiveRoster s hs.1 N a b g) (p := Q)).mpr
      have hR := bflLiveCopy_restrict s t hs ht hl hsub N a b g u hL
      rw [hP] at hR
      exact ⟨hR,hQ⟩)]
  apply Finset.sum_congr rfl
  intro f hf
  congr 1
  ext u
  have hq : Q f := ((Finset.mem_filter (s := ladderLiveRoster s hs.1 N a b g) (p := Q)).mp hf).2
  have hLeft : u ∈ W'.filter (fun z => Fin.init z = f) ↔ u ∈ W' ∧ Fin.init u = f :=
    Finset.mem_filter
  have hRestricted : u ∈ W' ↔ u ∈ W ∧ Q (Fin.init u) :=
    Finset.mem_filter
  have hRight : u ∈ ladderAppendFiber s v hs.1 N a b g f ↔ u ∈ W ∧ Fin.init u = f := by
    let A : Finset (Fin (s.last+1+1) → Fin N) :=
      ladderLiveRoster (ladderAppend s v) (by have := hs.1; change 1≤s.last+1; omega) N a b g
    let p (z : Fin (s.last+1+1) → Fin N) := Fin.init z = f
    unfold ladderAppendFiber
    exact @Finset.mem_filter (Fin (s.last+1+1) → Fin N) p
      (fun z => Fintype.decidablePiFintype (Fin.init z) f) A u

  constructor
  · intro hu
    obtain ⟨hL,hEq⟩ := hLeft.mp hu
    exact hRight.mpr ⟨(hRestricted.mp hL).1,hEq⟩
  · intro hu
    obtain ⟨hL,hEq⟩ := hRight.mp hu
    exact hLeft.mpr ⟨hRestricted.mpr ⟨hL,hEq.symm ▸ hq⟩,hEq⟩

theorem restricted_roster_append_bounds (s : LadderState) (v : Option ℕ)
    (hs : LadderGood s) (hv : ∀ x∈v,x<s.last) {N : ℕ}
    (a b : Fin N) (g : Graph) (Q : (Fin (s.last+1) → Fin N) → Prop)
    (dl du cl cu B : ℕ) (hB : s.last+1 ≤ B)
    (hh : BFLForwardHostBounds (N:=N) g dl du cl cu) :
    let A := (restrictedRoster s hs.1 N a b g Q).card
    let A' := (restrictedRoster (ladderAppend s v)
      (by have := hs.1; change 1≤s.last+1; omega) N a b g (fun u => Q (Fin.init u))).card
    A*((if v.isSome then cl else dl)-B) ≤ A' ∧
      A' ≤ A*(if v.isSome then cu else du) := by
  classical
  dsimp
  rw [restricted_roster_append_counts s v hs hv a b g Q]
  let lo := (if v.isSome then cl else dl)-B
  let hi := if v.isSome then cu else du
  let P := restrictedRoster s hs.1 N a b g Q
  have hLo : P.card*lo = ∑ _ ∈ P, lo := by simp
  have hHi : P.card*hi = ∑ _ ∈ P, hi := by simp
  change P.card*lo ≤ (∑ f ∈ P, _) ∧ (∑ f ∈ P, _) ≤ P.card*hi
  rw [hLo,hHi]
  have hFB (f : Fin (s.last+1) → Fin N) (hf : f ∈ P) :
     lo ≤ (ladderAppendFiber s v hs.1 N a b g f).card ∧
     (ladderAppendFiber s v hs.1 N a b g f).card ≤ hi := by
    have hL := (Finset.mem_filter.mp hf).1
    rw [ladderAppendFiber_card s v hs hv N a b g f hL]
    have hV := hh.candidates s v f hv ((bflRootedCopies_mem_iff _ hs.1 N a b g f).mp hL).1
    have hCd := forwardCandidates_card f (ladderForwardCandidates s v g f)
    refine ⟨?_,hCd.2.trans hV.2⟩
    exact (Nat.sub_le_sub_left hB _).trans ((Nat.sub_le_sub_right hV.1 _).trans hCd.1)
  exact ⟨Finset.sum_le_sum (fun f hf => (hFB f hf).1),Finset.sum_le_sum (fun f hf => (hFB f hf).2)⟩

theorem restricted_roster_step_bounds (s t : LadderState) (c : LadderLetter)
    (hs : LadderGood s) (h : ladderStep s c = some t)
    {N : ℕ} (a b : Fin N) (g : Graph) (Q : (Fin (s.last+1) → Fin N) → Prop) (dLo dHi cLo cHi B : ℕ)
    (hB : s.last+1 ≤ B)
    (H : BFLForwardHostBounds (N:=N) g dLo dHi cLo cHi) :
    let M := (restrictedRoster s hs.1 N a b g Q).card
    let M' := (restrictedRoster t (ladderStep_good_count _ _ _ hs h).1.1 N a b g
      (fun u => Q (bflRestrict s t (by rw [(ladderStep_good_count _ _ _ hs h).2.1]; omega) u))).card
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
  exact restricted_roster_append_bounds s v hs hv a b g Q dLo dHi cLo cHi B hB H


theorem bflRestrict_compose (s t u : LadderState) (hst : s.last ≤ t.last)
    (htu : t.last ≤ u.last) {N : ℕ} (f : Fin (u.last+1) → Fin N) :
    bflRestrict s t hst (bflRestrict t u htu f) =
      bflRestrict s u (hst.trans htu) f := by
  funext i
  rfl

theorem restricted_roster_run_bounds (s t : LadderState) (w : List LadderLetter)
    (hs : LadderGood s) (h : ladderRun s w = some t)
    {N : ℕ} (a b : Fin N) (g : Graph) (Q : (Fin (s.last+1) → Fin N) → Prop)
    (dLo dHi cLo cHi B : ℕ)
    (hB : s.last + w.length + 1 ≤ B)
    (H : BFLForwardHostBounds (N:=N) g dLo dHi cLo cHi) :
    let M := (restrictedRoster s hs.1 N a b g Q).card
    let M' := (restrictedRoster t (ladderRun_good_count _ _ _ hs h).1.1 N a b g
      (fun u => Q (bflRestrict s t (by rw [(ladderRun_good_count _ _ _ hs h).2.1]; omega) u))).card
    M * (w.map (choiceFactor (dLo-B) (cLo-B))).prod ≤ M' ∧
      M' ≤ M * (w.map (choiceFactor dHi cHi)).prod := by
  dsimp
  induction w generalizing s with
  | nil =>
    simp only [ladderRun,Option.some.injEq] at h
    subst t
    have he : (fun u => Q (bflRestrict s s le_rfl u)) = Q := by
      funext u
      congr
    simp [he]
  | cons c w ih =>
    cases he : ladderStep s c with
    | none => simp [ladderRun,he] at h
    | some u =>
      have hu := ladderStep_good_count s u c hs he
      have hBu : u.last+w.length+1 ≤ B := by simp only [List.length_cons] at hB; omega
      have hBs : s.last+1 ≤ B := by omega
      have hsu : s.last ≤ u.last := by omega
      have ht : ladderRun u w=some t := by simpa [ladderRun,he] using h
      have hstep := restricted_roster_step_bounds s u c hs he a b g Q dLo dHi cLo cHi B hBs H
      have hrun := ih u hu.1 ht (fun f => Q (bflRestrict s u hsu f)) hBu
      simp only [bflRestrict_compose] at hrun
      simp only [List.map_cons,List.prod_cons,← Nat.mul_assoc]
      exact ⟨(Nat.mul_le_mul_right _ hstep.1).trans hrun.1,
        hrun.2.trans (Nat.mul_le_mul_right _ hstep.2)⟩

end JSP960.BookPrivateCavity


