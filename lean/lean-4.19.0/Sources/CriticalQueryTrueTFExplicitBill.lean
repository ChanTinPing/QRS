module

public import CriticalQueryLatchedTrueTFReferenceTV
public import CriticalQueryTrueCostSmoothTail
@[expose] public section

/-! Fully explicit finite comparison for the coarse count/rank-bin
observable. This is a conditional theorem on one finite host, not a
claim about its unproved empirical/spectral asymptotics or exact endpoints. -/
namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Reference FIFO Poissonization
noncomputable section
variable {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]

theorem actual_rank_trace_vs_triangle_free_ER_with_smooth_bill
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Finset X)
    (hr : R.card≤(univ : Finset V).card) (J B W K D M : ℕ) (hK : 0<K) (hKr : K≤R.card)
    (hB : 0<B) (hBW : W≤(J+1)*B) (hGap : (K+1)*(D+1)≤Fintype.card V)
    (g : ℕ×ℕ→Prop)
    (hg : ∀ s,g s→s.1≤W ∧ s.2-s.1<R.card ∧ s.2-s.1≤K)
    (p u c C h d xs ys bs bl : ℝ)
    (hp : 0<p) (hp1 : p<1) (hc : 0≤c) (hu : 0≤u) (hC : 0≤C) (hh : 0<h)
    (hd : 0≤d) (hbs : 0<bs) (hbl : 0<bl)
    (hCal : u*c=(R.card:ℝ)*p^2)
    (hCode : ∀ x y,x≠y→codegreeOff G y x≤C)
    (hDeg : ∀ x,(hostHits G x (univ : Finset V)).card≤D) (x0 : V)
    (hBudget : (R.card:ℝ)*p*W+(K:ℝ)+W≤R.card) :
    let r := R.card
    let T := initCanonical (univ : Finset V) r hr
    let Law := canonicalPathLaw G T K []
    let N := (Fintype.card V:ℝ)
    let H := N-(K:ℝ)*((D:ℝ)+1)
    let Q := (r:ℝ)/H
    let a := max (C*Q) ((D:ℝ)/H)
    let τ := max (5/h) 4
    let base := 8*((D:ℝ)/(H-D))+4*D*Q^2+(Q*(W:ℝ)*C+u*c*W)^2/h+2*d*c*W
    let target := (K:ℝ)*base+xs/h+2*Q*ys+τ*(bs+bl)
    let out := trueVisibleFIFOReadout G T W (rankBin J B)
    let ok := fun hist : List (VisibleFIFOReport (Fin (J+1)) W) =>
      g (referenceLatchedCoordinates g hist)
    let P := fun hist=>arrivalLaw G (canonicalSchedule G T hist)
    let old := fun tr=>∑ i∈range K,actualCursorOldSquare G univ (truePathCursor G T K tr i)
    let badW := fun tr=>∃ i≤K,W<(active (truePathCursor G T K tr i).state.queue).length
    let smooth := fun (tr : Path (Arrival (V:=V)) K)=>
      (∀ i : Fin K,ok (readHistory out (pathReadAt K [] tr i).1) ∧
        trueRankPoissonReadGuard G T r J B W p h (pathReadAt K [] tr i).1 ∧
        H≤((truePathCursor G T K tr i.val).state.unseen.card:ℝ) ∧
        cursorQ (truePathCursor G T K tr i.val)≤Q ∧
        |cursorQ (truePathCursor G T K tr i.val)-u|≤d ∧
        (active (truePathCursor G T K tr i.val).state.queue).length≤W) ∧
      (∑ i : Fin K,visibleRowMeanSquare G r p (truePathCursor G T K tr i.val))-5*old tr≤xs ∧
      (∑ i : Fin K,visibleRowSlotError G J B c (truePathCursor G T K tr i.val))≤ys
    let refOut := referenceActionOut R (g ∘ (referenceActionCoordinates : RefFIFOState X→ℕ×ℕ))
      W (referenceRankBin J B)
    let a0 := (1-p^3)^r.choose 3
    let e0 := (r.choose 3:ℝ)*(3*(r:ℝ))*(p^5+p^6)
    let d0 := p^3*((K:ℝ)*(1+r*p))*(r.choose 2:ℝ)
    0≤target → e0+d0<a0 →
    EventTVBound (pushMass (mapPath Prod.fst K) (pathLaw (actualJointView P out) [] K).mass)
      (pushMass (referenceGraphReportPath refOut K 0)
        (tiltedMass (bitField (E:=Finset X) p hp.le hp1.le) (vetoWeight (erTriangleFree R))))
      (probability Law (fun tr=>¬smooth tr)+2*(probability Law badW+N*expCoeff ((D:ℝ)*(r/N)) M)+
        (Q^2*((K:ℝ)*C)*((K:ℝ)*(M.choose 3:ℝ)+N*expCoeff ((K:ℝ)*a) 3))/bs+
        (Q*(((K*(M*(M+2*M^2))):ℕ):ℝ)+Q*27*N*(2*(K:ℝ)^2*(W+1))*a^3)/bl+√target+
        (d0/(a0-e0)+(e0+d0)/(a0-(e0+d0))+√((K:ℝ)*referenceActionBill R.card K W p))) := by
  classical
  dsimp only
  intro he hTF
  let T := initCanonical (univ : Finset V) R.card hr
  let ok := fun hist : List (VisibleFIFOReport (Fin (J+1)) W)=>g (referenceLatchedCoordinates g hist)
  have hComparison := actual_true_vs_TF_ER_visible_rank_trace G T R J B W K g hB hBW hg
    p u c C h _ hp hp1 hc hh hCal hCode hBudget he K hTF
  have hTail := true_cost_tail_from_smooth_inputs G R.card hr J B W K D M hK hKr hB hGap
    p u c C h d xs ys bs bl hc hu hC hh hd hbs hbl hCode hDeg x0 ok
  intro event
  exact (hComparison event).trans (add_le_add_right (add_le_add_right hTail _) _)

#print axioms actual_rank_trace_vs_triangle_free_ER_with_smooth_bill
end
end JSP960.CriticalQuery.Predictable
