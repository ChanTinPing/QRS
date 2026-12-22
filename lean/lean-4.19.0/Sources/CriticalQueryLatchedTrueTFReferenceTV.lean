module

public import CriticalQueryTrueGuardedOracleTV
public import CriticalQueryReferenceActionTFOracle
@[expose] public section

/-! Exact composition for the actual fixed-size terminal-host query
and the actual triangle-free-conditioned independent-edge graph exploration. Their common
visible oracle is only an intermediate measure and disappears from
the conclusion. The true cumulative bill remains explicitly present. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FIFO FixedSample Reference Poissonization
noncomputable section
variable {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]

theorem actual_true_vs_TF_ER_visible_rank_trace
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : CanonicalCursor V)
    (R : Finset X) (J B W K : ℕ) (g : ℕ×ℕ→Prop)
    (hB : 0<B) (hBW : W≤(J+1)*B)
    (hg : ∀ s,g s→s.1≤W ∧ s.2-s.1<R.card ∧ s.2-s.1≤K)
    (p u c C h e : ℝ) (hp : 0<p) (hp1 : p<1) (hc : 0≤c) (hh : 0<h)
    (hCal : u*c=(R.card:ℝ)*p^2) (hCode : ∀ x y,x≠y→codegreeOff G y x≤C)
    (hBudget : (R.card:ℝ)*p*W+(K:ℝ)+W≤R.card) (he : 0≤e) (n : ℕ) :
    let P := fun hist=>arrivalLaw G (canonicalSchedule G T hist)
    let out := trueVisibleFIFOReadout G T W (rankBin J B)
    let refOut := referenceActionOut R (g ∘ (referenceActionCoordinates : RefFIFOState X→ℕ×ℕ))
      W (referenceRankBin J B)
    let ok := fun hist=>g (referenceLatchedCoordinates g hist)
    let cost := extraLatchedRawCost out ok (trueRankPoissonCost G T R.card J B W p u c C h)
    let a0 := (1-p^3)^R.card.choose 3
    let e0 := (R.card.choose 3:ℝ)*(3*(R.card:ℝ))*(p^5+p^6)
    let d0 := p^3*((n:ℝ)*(1+R.card*p))*(R.card.choose 2:ℝ)
    e0+d0<a0 →
    EventTVBound (pushMass (mapPath Prod.fst n) (pathLaw (actualJointView P out) [] n).mass)
      (pushMass (referenceGraphReportPath refOut n 0)
        (tiltedMass (bitField (E:=Finset X) p hp.le hp1.le) (vetoWeight (erTriangleFree R))))
      ((probability (pathLaw P [] n) (fun tr=>e<rawCostSum cost (finalHistory n [] tr))+√e)+
        (d0/(a0-e0)+(e0+d0)/(a0-(e0+d0))+√((n:ℝ)*referenceActionBill R.card K W p))) := by
  classical
  dsimp only
  intro hTF
  let Q := referenceLatchedIdeal R.card W J B p g
  let ok := fun hist : List (VisibleFIFOReport (Fin (J+1)) W)=>g (referenceLatchedCoordinates g hist)
  have hQ (hist) (hOk : ok hist) :
      Q hist=visibleFIFOPoisson R.card W p (rankBinSize (J:=J) B) hist := by
    unfold Q referenceLatchedIdeal
    exact ite_eq_left hOk
  have hTrue := true_visible_rank_trace_to_guarded_oracle G T R.card J B W n p u c C h e
    hc hh hCal hB hCode he Q ok hQ
  have hER := referenceAction_tf_latched_path_tv R g J B W K hB hBW hg p hp hp1 hBudget n hTF
  apply eventTVBound_triangle hTrue
  intro s
  simpa only [abs_sub_comm] using hER s

#print axioms actual_true_vs_TF_ER_visible_rank_trace
end
end JSP960.CriticalQuery.Predictable
