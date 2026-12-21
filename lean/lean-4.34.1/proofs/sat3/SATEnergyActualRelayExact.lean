module

public import SATEnergyMarkedRelayThreeInputs
public import SATEnergyActualBootFalse
@[expose] public section

/-!
# An actual soft-root clause stream is exactly a two-child observation

The stable root state is needed only to make the stored child ports
coincide with isolated reads. No root soft assignment or conflict is
fed into either child query. The result describes the entire synchronous
stream at a soft root using its actual child reports.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge

def starChildAt (p : WholeHalf) (s : Bool) (j : Fin (actualArm p s).1) (b : Bool) :
    PhysicalChildIndex p := ⟨s,j,b⟩

theorem ask_boofFalse_disjoint (i : Fin 3) (t : ℕ) (d : Bool) :
    Disjoint (actualAskEvent i t d) (actualBootFalseEvent i t) := by
  apply Set.disjoint_left.mpr
  intro x hX hY
  have hSoft : isolatedHardRead i x.1 = none := hX.1.1
  rcases hY with hh|hh
  · have hw : rootWarning x.1 = true := hh
    have hf : isolatedHardRead i x.1 = some false :=
      (isolatedHard_matches i x).symm.trans ((isolatedHard_false i (buildIsolatedHalf x)).mpr hw)
    rw [hf] at hSoft
    cases hSoft
  · have hu : isolatedClock i t (buildIsolatedHalf x) = t := hX.1.2
    exact (lt_irrefl t) (by simpa only [hu] using hh.2.1)

theorem starRelay_exact (p : WholeHalf) (r : ChildHistoryFamily p) (Z : HalfClockLabels)
    (i : Fin 3) (s : Bool) (j : Fin (actualArm p s).1) (t : ℕ)
    (hs : trueSoft (starClockWorld i p r Z) none i)
    (hb : ∀ b d,(r (starChildAt p s j b) d).1 = indexedPhysicalHalf p (starChildAt p s j b)) :
    let w := starClockWorld i p r Z
    let c : PhysicalRootClause := some ((i,[]),s,j.val)
    actualClockHistory w (t+1) (c,0) t ↔
      ∃ b,actualChildInput p r Z (starChildAt p s j b) ∈ actualAskEvent i t false ∧
        actualChildInput p r Z (starChildAt p s j (!b)) ∈ actualBootFalseEvent i t := by
  let w := starClockWorld i p r Z
  let c : PhysicalRootClause := some ((i,[]),s,j.val)
  let x := fun b => actualChildInput p r Z (starChildAt p s j b)
  change actualClockHistory w (t+1) (c,0) t ↔
    ∃ b,x b ∈ actualAskEvent i t false ∧ x (!b) ∈ actualBootFalseEvent i t
  have hExists : rootClauseExists w.1.1 c := by
    exact ⟨nil_mem_boundedAddresses 0 _,by simpa only [w,rootChildCount,walkHalves,starClockWorld_own_bare] using j.isLt⟩
  have he (b : Bool) : namedRootPort c (branchSidePort b) = ((i,[(s,j.val,b)]),true) :=
    namedBranchEndpoint i (s,j.val,b)
  have hard (b : Bool) : sceneHardMark w.1 (namedRootPort c (branchSidePort b)).1 =
      isolatedHardRead i (x b).1 := by
    rw [he]
    exact actualStarEndpointHard i p r Z (starChildAt p s j b) (hb b) hs
  have query (b : Bool) (d : ℕ) : trueCavityReq w (actualClockHistory w d) c (branchSidePort b) =
      trueCavityReq (inputClockWorld i (x b)) (actualClockHistory (inputClockWorld i (x b)) d) none i :=
    actualStarEndpoint_queryInput i p r Z (starChildAt p s j b) (hb b) hs d
  have tie (b : Bool) : trueTie w c (branchSidePort b) = trueTie (inputClockWorld i (x b)) none i := by
    funext r'
    exact actualStarEndpoint_tie i p r Z (starChildAt p s j b) r'
  have fallback (b : Bool) : trueFallback w c (branchSidePort b) = trueFallback (inputClockWorld i (x b)) none i :=
    actualStarEndpoint_fallback i p r Z (starChildAt p s j b)
  rw [actualClockHistory_writes,actualRound_update]
  change (∃ k,helperReady w (actualClockHistory w t) t (c,0) k ∧
    trueCavityReq w (actualClockHistory w (t+1)) c k t false) ↔ _
  constructor
  · rintro ⟨k,⟨_,hNo,_,hne,hSk,hclk,hold⟩,hReq⟩
    obtain ⟨b,rfl⟩ := branchSidePort_exhaust k hne
    refine ⟨b,⟨⟨?_,?_⟩,?_⟩,?_⟩
    · rw [← hard]; exact hSk
    · change firstClock t (trueCavityReq (inputClockWorld i (x b))
        (actualClockHistory (inputClockWorld i (x b)) t) none i) = t
      rw [← query b t]; exact hclk
    · change trueCavityReq (inputClockWorld i (x b)) (actualClockHistory (inputClockWorld i (x b)) (t+1))
        none i t false
      rwa [← query b (t+1)]
    by_cases ho : trueSoft w c (branchSidePort (!b))
    · have hRead := hold (branchSidePort (!b)) (branchSidePort_distinct b) (branchSidePort_nonzero (!b)) ho
      rw [query (!b) t,tie (!b),fallback (!b)] at hRead
      exact Or.inr ⟨(hard (!b)).symm ▸ ho,hRead.1,hRead.2⟩
    · have hn : sceneHardMark w.1 (namedRootPort c (branchSidePort (!b))).1 ≠ some true := by
        have hn := hNo (branchSidePort (!b))
        change sceneHardMark w.1 (namedRootPort c (branchSidePort (!b))).1 ≠
          some (namedRootPort c (branchSidePort (!b))).2 at hn
        rw [he] at hn ⊢
        exact hn
      have hf : isolatedHardRead i (x (!b)).1 = some false := by
        rw [← hard]
        cases hM : sceneHardMark w.1 (namedRootPort c (branchSidePort (!b))).1 with
        | none => exact (ho hM).elim
        | some b => cases b; rfl; exact (hn hM).elim
      exact Or.inl ((isolatedHard_false i (buildIsolatedHalf (x (!b)))).mp
        ((isolatedHard_matches i (x (!b))).trans hf))
  · rintro ⟨b,hAsk,hBoot⟩
    have hs0 : trueSoft w c 0 := hs
    have hSk : trueSoft w c (branchSidePort b) :=
      (hard b).trans hAsk.1.1
    have hn (b' : Bool) (hb' : x b' ∈ actualBootFalseEvent i t) :
        sceneHardMark w.1 (namedRootPort c (branchSidePort b')).1 ≠ some true := by
      rw [hard]
      rcases hb' with hh|hh
      · have hw : rootWarning (x b').1 = true := hh
        have hf := (isolatedHard_matches i (x b')).symm.trans
          ((isolatedHard_false i (buildIsolatedHalf (x b'))).mpr hw)
        rw [hf]
        decide
      · have hf : isolatedHardRead i (x b').1 = none := hh.1
        rw [hf]
        decide
    have hNo : trueNoHard w c := by
      intro k
      by_cases hk : k=0
      · subst k
        have h0 : sceneHardMark w.1 (namedRootPort c 0).1 = none := hs0
        rw [h0]
        simp
      · obtain ⟨d,rfl⟩ := branchSidePort_exhaust k hk
        have heLit : (namedRootPort c (branchSidePort d)).2 = true := by rw [he]
        rw [heLit]
        by_cases hd : d=b
        · subst d
          have h0 : sceneHardMark w.1 (namedRootPort c (branchSidePort b)).1 = none := hSk
          rw [h0]
          decide
        · have he' : d = !b := by cases b <;> cases d <;> simp_all
          subst d
          exact hn (!b) hBoot
    refine ⟨branchSidePort b,⟨hExists,hNo,hs0,branchSidePort_nonzero b,hSk,?_ ,?_⟩,?_⟩
    · rw [query b t]
      exact hAsk.1.2
    · intro k hnk hk hsoft
      obtain ⟨d,rfl⟩ := branchSidePort_exhaust k hk
      have hd : d≠b := fun h => hnk (congrArg branchSidePort h)
      have he' : d = !b := by cases b <;> cases d <;> simp_all
      subst d
      have hf : isolatedHardRead i (x (!b)).1 = none := (hard (!b)).symm ▸ hsoft
      rw [query (!b) t,tie (!b),fallback (!b)]
      rcases hBoot with hhard|hsoftOld
      · have hw : rootWarning (x (!b)).1 = true := hhard
        have ht := (isolatedHard_matches i (x (!b))).symm.trans
          ((isolatedHard_false i (buildIsolatedHalf (x (!b)))).mpr hw)
        rw [ht] at hf
        cases hf
      · exact hsoftOld.2
    · rw [query b (t+1)]
      exact hAsk.2

#print axioms starRelay_exact
end Response.SATModel.EnergyBridge
