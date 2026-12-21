module

public import CriticalQueryTruePoissonTrace
@[expose] public section

/-! Change the visible auxiliary oracle only after its own stop latch.
Before that, the true per-step comparison uses the very same numerical
bill; after that its raw cost is charged the universal maximum two. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FIFO FixedSample
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def extraLatchedRawCost {A Z : Type*} (out : List Z→Z→A) (ok : List A→Prop)
    (cost : List Z→ℝ) (hist : List Z) : ℝ := by
  classical
  exact if ok (readHistory out hist) then cost hist else 2

theorem true_visible_rank_trace_to_guarded_oracle (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : CanonicalCursor V) (r J B W K : ℕ) (p u c C h e : ℝ) (hc : 0≤c) (hh : 0<h)
    (hCal : u*c=(r:ℝ)*p^2) (hB : 0<B) (hCode : ∀ x y,x≠y→codegreeOff G y x≤C)
    (he : 0≤e)
    (Q : List (VisibleFIFOReport (Fin (J+1)) W)→FiniteLaw (VisibleFIFOReport (Fin (J+1)) W))
    (ok : List (VisibleFIFOReport (Fin (J+1)) W)→Prop)
    (hQ : ∀ hist,ok hist→Q hist=visibleFIFOPoisson r W p (rankBinSize (J:=J) B) hist) :
    let P := fun hist=>arrivalLaw G (canonicalSchedule G T hist)
    let out := trueVisibleFIFOReadout G T W (rankBin J B)
    let cost := extraLatchedRawCost out ok (trueRankPoissonCost G T r J B W p u c C h)
    EventTVBound (pushMass (mapPath Prod.fst K) (pathLaw (actualJointView P out) [] K).mass)
      (pathLaw Q [] K).mass
      (probability (pathLaw P [] K) (fun tr=>e<rawCostSum cost (finalHistory K [] tr))+√e) := by
  dsimp only
  apply true_raw_cost_visible_TV_on_compatible_histories _ _ _ (none : Arrival (V:=V)) _ _ K e he
  intro hist hComp
  rw [readCompatible_defines_visible_history _ _ hComp]
  unfold extraLatchedRawCost
  split
  · rename_i hOk
    rw [hQ _ hOk]
    exact true_rank_poisson_local_bill G T r J B W p u c C h hc hh hCal hB hCode (hist.map Prod.snd)
  · rw [hsq_aff]
    have hA : 0≤aff
      (mapLaw (arrivalLaw G (canonicalSchedule G T (hist.map Prod.snd)))
        (trueVisibleFIFOReadout G T W (rankBin J B) (hist.map Prod.snd)))
      (Q (readHistory (trueVisibleFIFOReadout G T W (rankBin J B)) (hist.map Prod.snd))) :=
      sum_nonneg (fun _ _=>mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    linarith

#print axioms true_visible_rank_trace_to_guarded_oracle
end
end JSP960.CriticalQuery.Predictable
