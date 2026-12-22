module

public import CriticalQueryPhysicalLiteralConnectorProduct
public import CriticalQueryPhysicalRawRateVector
@[expose] public section

/-! Chronological product tests can be checked only on real positive
prefixes of the chosen script. The selected partial sibling index is
strictly below the actual prescribed offspring count, not just its cap. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def LiteralExposureAt
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (Φ : List V→ℝ) (h : List (IntegerAction W×OrderedArrival W V)) (a : IntegerAction W) : Prop :=
  let act := canonicalArrival (orderedFineCursor G T W h)
  let ls := chronologicalOrderedBirths h
  match act,a with
  | .root U hU,none =>
      pathMean (uniformRootLaw U hU) (fun x=>Φ (ls++[x]))≤Φ ls
  | .pop x U _ _,some m =>
      ∀ (B : Finset V) (hB : B.Nonempty) (used : List V),
      B⊆hostHits G x U→(hostHits G x U).card≤B.card+used.length→used.length<m.val→
      pathMean (uniformRootLaw B hB) (fun y=>Φ (ls++used++[y]))≤Φ (ls++used)
  | _,_ => True

theorem literal_exposure_at_gives_macro_potential
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V) (W : ℕ)
    (Φ : List V→ℝ) (h : List (IntegerAction W×OrderedArrival W V)) (a : IntegerAction W)
    (hPhi : LiteralExposureAt G T W Φ h a) :
    pathMean (orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h)) a)
      (fun z=>Φ (chronologicalOrderedBirths ((a,z)::h)))≤Φ (chronologicalOrderedBirths h) := by
  have hIdle : pathMean (dummy (none : OrderedArrival W V))
      (fun z=>Φ (chronologicalOrderedBirths ((a,z)::h)))≤Φ (chronologicalOrderedBirths h) := by
    simp [pathMean,dummy,chronologicalOrderedBirths,orderedArrivalBirthList]
  cases hAct : canonicalArrival (orderedFineCursor G T W h) with
  | inactive => cases a <;> exact hIdle
  | root U hU =>
    cases a with
    | none =>
      unfold orderedCursorUpdate
      rw [pathMean_mapLaw]
      simpa only [LiteralExposureAt,hAct] using! hPhi
    | some m => exact hIdle
  | pop x U k hk =>
    cases a with
    | none => exact hIdle
    | some m =>
      let B := hostHits G x U
      by_cases hm : m.val≤(hostHits G x U).card
      · simp only [orderedCursorUpdate,dite_eq_left hm,physicalOrderedChildFiber,pathMean_mapLaw]
        change pathMean (trueUniformOrderedDraw m.val B hm)
          (fun w=>Φ (chronologicalOrderedBirths h++drawnOrderList m.val w))≤_
        simp only [LiteralExposureAt,hAct] at hPhi
        have H := physical_literal_birth_micro_potential B m.val Φ (chronologicalOrderedBirths h)
          hPhi m.val B hm [] Subset.rfl (by simp) (by simp)
        simpa only [List.append_nil] using H
      · simpa only [orderedCursorUpdate,dite_eq_right hm] using hIdle

theorem literal_exposure_along_good_script
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V) (room : ℝ)
    (hRoom : ∀ x,room≤((neighbors G x).card:ℝ))
    (Φ : List V→ℝ) (whole : List (IntegerAction W))
    (hStep : ∀ (past : List (IntegerAction W×OrderedArrival W V)) (b : IntegerAction W),
       PairReplayLedger G T W d Wh.r Wh.cap past →
       (∃ rest,whole=rest++b::past.map Prod.fst) →
       ordinalCountActionGood (ordinalFromCounts (past.map Prod.fst)) Wh.cap b →
       LiteralExposureAt G T W Φ past b)
    (n : ℕ) (h : List (IntegerAction W×OrderedArrival W V)) (a : Path (IntegerAction W) n)
    (hWhole : whole=finalHistory n (h.map Prod.fst) a)
    (hA : ordinalCountScriptGood Wh.cap n (h.map Prod.fst) a)
    (hL : PairReplayLedger G T W d Wh.r Wh.cap h) (hLen : h.length+n≤Wh.K) :
    pathMean (orderedFixedReferenceCounts G T W n h a)
      (fun z=>Φ (chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a z))))≤
        Φ (chronologicalOrderedBirths h) := by
  induction n generalizing h with
  | zero =>
    change pathMean (nilLaw : FiniteLaw PUnit.{1}) (fun _=>Φ (chronologicalOrderedBirths h))≤
      Φ (chronologicalOrderedBirths h)
    simp [pathMean,nilLaw]
  | succ n ih =>
    let Q := orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h)) a.1
    have hFeas := pair_replay_ledger_forces_feasible G T W d Wh.r Wh.cap Wh.K Wh.Δ Wh.B room
      h a.1 hL hA.1 (by omega) Wh.quota Wh.codegrees Wh.degrees Wh.enoughFresh hRoom Wh.hostSize
    have hEx : ∃ rest,whole=rest++a.1::h.map Prod.fst := by
      refine ⟨finalHistory n [] a.2,?_⟩
      rw [hWhole]
      exact finalHistory_append_old n [] (a.1::h.map Prod.fst) a.2
    change pathMean (join Q (fun y=>orderedFixedReferenceCounts G T W n ((a.1,y)::h) a.2))
      (fun z=>Φ (chronologicalOrderedBirths (finalHistory n ((a.1,z.1)::h) (zipCountLabels n a.2 z.2))))≤_
    rw [pathMean_join_exact]
    refine (sum_le_sum (s:=(univ : Finset (OrderedArrival W V))) (f:=_)
      (g:=fun y=>Q.mass y*Φ (chronologicalOrderedBirths ((a.1,y)::h))) (fun y _=>?_)).trans ?_
    · by_cases hy : 0<Q.mass y
      · have hNext := positive_fixed_count_advances_replay_ledger G T W d room ((Wh.K*Wh.B+Wh.K:ℕ):ℝ)
          Wh.r Wh.cap h a.1 y hL hA.1 hFeas hy
        have H := ih ((a.1,y)::h) a.2 hWhole hA.2 hNext.2 (by simp only [List.length_cons]; omega)
        exact mul_le_mul_of_nonneg_left H hy.le
      · simp only [le_antisymm (not_lt.mp hy) (Q.nonneg y),zero_mul,le_refl]
    · exact literal_exposure_at_gives_macro_potential G T W Φ h a.1 (hStep h a.1 hL hEx hA.1)

#print axioms literal_exposure_along_good_script
end
end JSP960.CriticalQuery.FixedSample
