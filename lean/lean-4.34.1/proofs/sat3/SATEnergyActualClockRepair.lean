module

public import SATEnergyActualMicrobatchMeasurable
public import SATEnergyActualHistory
@[expose] public section

/-!
# Same physical variable assignment: testing-clause failure implies a clock tie

The completed countable least history reproduces each actual testing
query. Adding a testing clause back adds one satisfying stream at each
of its named ports and no other stream. Thus the finite-clock lemma
applies to one measurable shared assignment on the genuine rooted
marked experiment, rather than to separate hypothetical answers.
-/
noncomputable section
open scoped Classical
open MeasureTheory Filter Finset
namespace Response.SATModel.EnergyBridge

def trueSoftSet (w : RootClockWorld) (c : PhysicalRootClause) : Finset (Fin 3) :=
  univ.filter (fun j => trueSoft w c j)

theorem trueCavityReq_congr_round (w : RootClockWorld) {p q : ActualHistory} {t : ℕ}
    (h : ∀ e,p e t = q e t) (c : PhysicalRootClause) (j : Fin 3) (b : Bool) :
    trueCavityReq w p c j t b = trueCavityReq w q c j t b := by
  simp only [trueCavityReq,h]

theorem actualClockHistory_replays_testing (w : RootClockWorld) {r L : ℕ} (hr : r < L)
    (c : PhysicalRootClause) (j : Fin 3)
    (hc : rootClauseExists w.1.1 c) (hn : trueNoHard w c) (hs : trueSoft w c j) :
    actualClockHistory w L (c,j) r ↔
      testClauseExtra (trueSoftSet w c) L (trueCavityReq w (actualClockHistory w L) c)
        (trueTie w c) (trueFallback w c) j r := by
  let p := actualClockHistory w r
  let q := actualClockHistory w L
  let written := writeActualRound p r (trueRound w p r)
  have hwn (e : ActualRootPort) : q e r = written e r :=
    actualClockHistory_frozen w (r+1) L (Nat.succ_le_of_lt hr) e r (Nat.lt_succ_self r)
  have hearly (t : ℕ) (ht : t < r) (k : Fin 3) (b : Bool) :
      trueCavityReq w p c k t b = trueCavityReq w q c k t b :=
    trueCavityReq_congr_round w
      (fun e => (actualClockHistory_frozen w r L hr.le e t ht).symm) c k b
  have hnow (k : Fin 3) :
      trueCavityReq w written c k r false = trueCavityReq w q c k r false :=
    trueCavityReq_congr_round w (fun e => (hwn e).symm) c k false
  have hf (k : Fin 3) :
      firstClock r (trueCavityReq w p c k) = firstClock r (trueCavityReq w q c k) :=
    firstClock_congr_prefix _ (fun t ht b => hearly t ht k b)
  have hb (k : Fin 3) :
      clockBit r (trueCavityReq w p c k) (trueTie w c k) (trueFallback w c k) =
        clockBit r (trueCavityReq w q c k) (trueTie w c k) (trueFallback w c k) :=
    clockBit_congr_prefix _ (fun t ht b => hearly t ht k b) _ _
  have hsameday (k : Fin 3) :
      (firstClock r (trueCavityReq w p c k)=r ∧ trueCavityReq w written c k r false) ↔
        (firstClock L (trueCavityReq w q c k)=r ∧ trueCavityReq w q c k r false) := by
    rw [hf,hnow]
    constructor
    · rintro ⟨ht,hq⟩
      exact ⟨(firstClock_at_iff_unset hr _ hq).mpr ht,hq⟩
    · rintro ⟨ht,hq⟩
      exact ⟨(firstClock_at_iff_unset hr _ hq).mp ht,hq⟩
  have hBefore (k : Fin 3) :
      (firstClock r (trueCavityReq w p c k)<r ∧
        clockBit r (trueCavityReq w p c k) (trueTie w c k) (trueFallback w c k)=false) ↔
        (firstClock L (trueCavityReq w q c k)<r ∧
          clockBit L (trueCavityReq w q c k) (trueTie w c k) (trueFallback w c k)=false) := by
    rw [hf,hb]
    constructor
    · rintro ⟨ht,hv⟩
      obtain ⟨hL,hb⟩ := clockBit_cap_known hr.le (trueCavityReq w q c k) (trueTie w c k) (trueFallback w c k) ht
      have hclock := firstClock_cap hr.le (trueCavityReq w q c k)
      rw [min_eq_right hL.le] at hclock
      exact ⟨hclock ▸ ht,hb.trans hv⟩
    · rintro ⟨hL,hv⟩
      have ht := firstClock_cap hr.le (trueCavityReq w q c k)
      rw [min_eq_right hL.le] at ht
      obtain ⟨_,hbit⟩ := clockBit_cap_known hr.le (trueCavityReq w q c k) (trueTie w c k)
        (trueFallback w c k) (ht.symm ▸ hL)
      exact ⟨ht.symm ▸ hL,hbit.symm.trans hv⟩
  change q (c,j) r ↔ _
  rw [hwn (c,j)]
  change (if r = r then trueRound w p r (c,j) else p (c,j) r) ↔ _
  rw [ite_eq_left rfl,actualRound_update]
  unfold testClauseExtra cavityClocks cavityBits helperReady
  constructor
  · rintro ⟨k,⟨_,_,_,hne,hsoft,hclock,hpast⟩,hq⟩
    obtain ⟨hL,hcurrent⟩ := (hsameday k).mp ⟨hclock,hq⟩
    refine ⟨k,mem_filter.mpr ⟨mem_univ _,hsoft⟩,hne,hL,hcurrent,?_⟩
    intro u hu hk hj
    exact (hBefore u).mp (hpast u hk hj (mem_filter.mp hu).2)
  · rintro ⟨k,hsoft,hne,hL,hcurrent,hpast⟩
    obtain ⟨hclock,hq⟩ := (hsameday k).mpr ⟨hL,hcurrent⟩
    refine ⟨k,⟨hc,hn,hs,hne,(mem_filter.mp hsoft).2,hclock,?_⟩,hq⟩
    intro u hk hj hu
    exact (hBefore u).mpr (hpast u (mem_filter.mpr ⟨mem_univ _,hu⟩) hk hj)

def fullTrueVariableReq (w : RootClockWorld) (past : ActualHistory)
    (v : PhysicalRootVariable) : BinaryRequests :=
  fun r b => trueProposal w v r b ∨
    ∃ e : ActualRootPort,(namedRootPort e.1 e.2).1 = v ∧ (namedRootPort e.1 e.2).2 = b ∧ past e r

def actualRootAssignment (w : RootClockWorld) (L : ℕ) (v : PhysicalRootVariable) : Bool :=
  match sceneHardMark w.1 v with
  | some b => b
  | none => clockBit L (fullTrueVariableReq w (actualClockHistory w L) v)
      (fun t => (w.2.1 v t).2) (w.2.2 v)

theorem fullTrueVariableReq_restore (w : RootClockWorld) (past : ActualHistory)
    (c : PhysicalRootClause) (j : Fin 3) :
    frameRequests (namedRootPort c j).2 (fullTrueVariableReq w past (namedRootPort c j).1) =
      addTrueRequests (trueCavityReq w past c j) (past (c,j)) := by
  funext r b
  apply propext
  have hb : (namedRootPort c j).2 = frameBit (namedRootPort c j).2 b ↔ b = true := by
    cases h : (namedRootPort c j).2 <;> cases b <;> decide
  constructor
  · rintro (h|⟨⟨k,i⟩,hv,hs,he⟩)
    · exact Or.inl (Or.inl h)
    · by_cases hk : k = c
      · subst k
        have hi : i=j := namedRootPort_distinct c hv
        subst i
        exact Or.inr ⟨hb.mp hs,he⟩
      · exact Or.inl (Or.inr ⟨(k,i),⟨hk,hv,hs⟩,he⟩)
  · rintro ((h|⟨e,hc,h⟩)|⟨ht,he⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e,hc.2.1,hc.2.2,h⟩
    · exact Or.inr ⟨(c,j),rfl,hb.mpr ht,he⟩

theorem actualRootAssignment_side (w : RootClockWorld) (L : ℕ) (c : PhysicalRootClause)
    (j : Fin 3) (hc : rootClauseExists w.1.1 c) (hn : trueNoHard w c) (hs : trueSoft w c j) :
    actualRootAssignment w L (namedRootPort c j).1 = (namedRootPort c j).2 ↔
    fullSideBit (trueSoftSet w c) L (trueCavityReq w (actualClockHistory w L) c)
      (trueTie w c) (trueFallback w c) j = true := by
  have hmark : sceneHardMark w.1 (namedRootPort c j).1 = none := hs
  rw [actualRootAssignment,hmark,← frameBit_eq_true,← clockBit_frame,fullTrueVariableReq_restore]
  have he (t : ℕ) (ht : t < L) (b : Bool) :
      addTrueRequests (trueCavityReq w (actualClockHistory w L) c j) (actualClockHistory w L (c,j)) t b =
      addTrueRequests (trueCavityReq w (actualClockHistory w L) c j)
        (testClauseExtra (trueSoftSet w c) L (trueCavityReq w (actualClockHistory w L) c)
          (trueTie w c) (trueFallback w c) j) t b := by
    simp only [addTrueRequests]
    rw [propext (actualClockHistory_replays_testing w ht c j hc hn hs)]
  unfold fullSideBit
  exact Iff.of_eq (congrArg (fun b : Bool => b = true)
    (clockBit_congr_prefix L he (trueTie w c j) (trueFallback w c j)))

theorem actualRoot_failure_implies_tie (w : RootClockWorld) (hw : sceneMatches w.1) (L : ℕ)
    (hf : ∀ j,actualRootAssignment w L (namedRootPort none j).1 ≠ (namedRootPort none j).2) :
    ∃ i ∈ trueSoftSet w none,∃ j ∈ trueSoftSet w none,i < j ∧
      firstClock L (trueCavityReq w (actualClockHistory w L) none i) =
        firstClock L (trueCavityReq w (actualClockHistory w L) none j) := by
  have hn : trueNoHard w none := by
    intro j hj
    apply hf j
    have hmark : sceneHardMark w.1 (namedRootPort none j).1 = some (namedRootPort none j).2 := hj
    simp [actualRootAssignment,hmark]
  have hset : trueSoftSet w none = (sceneRootHardCover w.1).Soft 0 := by
    ext j
    constructor
    · intro h
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    · intro h
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  have hsize : 2 ≤ (trueSoftSet w none).card := by
    rw [hset]
    exact (sceneRootHardCover w.1).two_soft (sceneRootHardCover_good w.1 hw) hn
  by_contra! ht
  have hi : Set.InjOn (fun j => firstClock L (trueCavityReq w (actualClockHistory w L) none j))
        ((trueSoftSet w none : Finset (Fin 3)) : Set (Fin 3)) := by
    intro i hi j hj h
    rcases lt_trichotomy i j with he|he|he
    · exact (ht i hi j hj he h).elim
    · exact he
    · exact (ht j hj i hi he h.symm).elim
  obtain ⟨j,hJ,hT⟩ := shared_clock_clause (trueSoftSet w none) L
    (trueCavityReq w (actualClockHistory w L) none) (trueTie w none) (trueFallback w none) hsize hi
  exact hf j ((actualRootAssignment_side w L none j trivial hn (mem_filter.mp hJ).2).mpr hT)

theorem actualRootAssignment_measurable (L : ℕ) (v : PhysicalRootVariable) :
    Measurable (fun w => actualRootAssignment w L v) := by
  have hreq (r : ℕ) (b : Bool) : Measurable (fun w =>
      fullTrueVariableReq w (actualClockHistory w L) v r b) :=
    (trueProposal_measurable v r b).or (Measurable.exists (fun e =>
      measurable_const.and (measurable_const.and (actualClockHistory_measurable L e r))))
  have hTie (t : ℕ) : Measurable (fun w : RootClockWorld => (w.2.1 v t).2) :=
    measurable_snd.comp ((measurable_pi_apply t).comp ((measurable_pi_apply v).comp
      (measurable_fst.comp measurable_snd)))
  have hF : Measurable (fun w : RootClockWorld => w.2.2 v) :=
    (measurable_pi_apply v).comp (measurable_snd.comp measurable_snd)
  have hb := clockBit_measurable _ L hreq _ hTie _ hF
  let pick : Option Bool × Bool → Bool := fun q => q.1.getD q.2
  have hp : Measurable pick := measurable_of_finite _
  have he : (fun w => actualRootAssignment w L v) = (fun w =>
      pick (sceneHardMark w.1 v,clockBit L (fullTrueVariableReq w (actualClockHistory w L) v)
        (fun t => (w.2.1 v t).2) (w.2.2 v))) := by
    funext w
    unfold actualRootAssignment pick
    cases sceneHardMark w.1 v <;> rfl
  rw [he]
  exact hp.comp (((sceneHardMark_measurable v).comp measurable_fst).prodMk hb)

#print axioms actualRootAssignment_measurable
#print axioms actualClockHistory_replays_testing
#print axioms actualRootAssignment_side
#print axioms actualRoot_failure_implies_tie
end Response.SATModel.EnergyBridge