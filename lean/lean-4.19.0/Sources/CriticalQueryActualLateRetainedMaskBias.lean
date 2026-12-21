module

public import CriticalQueryActualLateMaskedHazard
public import CriticalQueryActualLateLayerFarPlan
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]

/-- A determinant of the observed count history, not of the unseen host
labels: only separated old-active endpoints are present in the mask. -/
theorem fixed_count_clean_cut_masked_surplus_bias
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (n L radius : ℕ)
    (ε : ℝ) (hε : 0≤ε) (a : Path (IntegerAction W) n)
    (hReplay : PairReplayLedger G T W d Wh.r Wh.cap h)
    (hLen : h.length+n≤Wh.K)
    (hCounts : ordinalCountScriptGood Wh.cap n (h.map Prod.fst) a)
    (hOld : ordinalCountListGood Wh.cap (h.map Prod.fst))
    (hGood : ordinalCountListGood Wh.cap (finalHistory n (h.map Prod.fst) a))
    (hNon : ∀ b∈finalHistory n [] a,b≠none)
    (hReady : (layerOrdinalFromCounts (h.map Prod.fst)).queue.next=[])
    (S : Finset A) (x : ℕ) (y : ↥S→ℕ) (u : ℕ) (v : ↥S→ℕ)
    (hx : x∈(ordinalFromCounts (finalHistory n (h.map Prod.fst) a)).queue)
    (hy : ∀ i, y i∈(ordinalFromCounts (finalHistory n (h.map Prod.fst) a)).queue)
    (hu : frozenBirthOrdinalDepth (finalHistory n (h.map Prod.fst) a) x =
      (layerOrdinalFromCounts (h.map Prod.fst)).queue.generation+u)
    (hv : ∀ i,frozenBirthOrdinalDepth (finalHistory n (h.map Prod.fst) a) (y i) =
      (layerOrdinalFromCounts (h.map Prod.fst)).queue.generation+v i)
    (hFar : ∀ i,y i∉ordinalClosedBall (ordinalFromCounts (finalHistory n (h.map Prod.fst) a)) radius x)
    (hRad : ∀ i,u+v i≤radius) (hSum : ∀ i,u+v i≤L)
    (hMix : ∀ i, (FixedRawHostWindow.ω G Wh)^u*(2*(Fintype.card V:ℝ))≤ε ∧
      (FixedRawHostWindow.ω G Wh)^(v i)*(2*(Fintype.card V:ℝ))≤ε) :
    let D := FixedRawHostWindow.mean G
    let Q := orderedFixedReferenceCounts G T W n h a
    let lr := fun z=>chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a z))
    let rates := fun z i=>codegreeOff G ((lr z).getD x d) ((lr z).getD (y i) d)/D
    hazardL1 (hazardMean Q (fun z=>maskedOrdinalRates S (rates z)))
      (maskedOrdinalRates S (fun _=>D/((Fintype.card V:ℝ)-1)))≤
      (S.card:ℝ)*FixedRawHostWindow.rateBill G Wh L ε := by
  classical
  let old := h.map Prod.fst
  let new := finalHistory n [] a
  have he : finalHistory n old a=new++old := by
    exact finalHistory_append_old n [] old a
  have hPlan (i : ↥S) :
      ∃ e : RawEndpointPlan (ordinalFromCounts (finalHistory n old a)) (ordinalFromCounts old).known
        L (FixedRawHostWindow.ω G Wh) ε (Fintype.card V:ℝ),
        e.L.vertex (Fin.last e.l)=x ∧ e.R.vertex (Fin.last e.r)=y i := by
    rw [he]
    apply literal_clean_cut_retained_far_pair_plan Wh.cap old new (he ▸ hGood) hOld hNon hReady
      x (y i) u (v i) L radius (FixedRawHostWindow.ω G Wh) ε (Fintype.card V:ℝ)
      (he ▸ hx) (he ▸ hy i) (he ▸ hu) (he ▸ hv i) (he ▸ hFar i) (hRad i) (hSum i) (hMix i)
  let e := fun i=>Classical.choose (hPlan i)
  have hEnds (i : ↥S) : (e i).L.vertex (Fin.last (e i).l)=x ∧
      (e i).R.vertex (Fin.last (e i).r)=y i := Classical.choose_spec (hPlan i)
  have hRate := actual_fifo_rate_vector_fixed_cut G Wh T W d h n L ε hε a hReplay hLen hCounts e
  let D := FixedRawHostWindow.mean G
  let Q := orderedFixedReferenceCounts G T W n h a
  let lr := fun z=>chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a z))
  let rates := fun z (i : ↥S)=>codegreeOff G ((lr z).getD x d) ((lr z).getD (y i) d)/D
  have hh : (fun z i=>codegreeOff G ((e i).eval d (lr z)).1 ((e i).eval d (lr z)).2/D)=rates := by
    funext z i
    unfold RawEndpointPlan.eval
    change codegreeOff G ((lr z).getD ((e i).L.vertex (Fin.last (e i).l)) d)
      ((lr z).getD ((e i).R.vertex (Fin.last (e i).r)) d)/D=rates z i
    rw [(hEnds i).1,(hEnds i).2]
  change hazardL1 (hazardMean Q (fun z i=>codegreeOff G ((e i).eval d (lr z)).1
    ((e i).eval d (lr z)).2/D)) (fun _=>D/((Fintype.card V:ℝ)-1))≤_ at hRate
  rw [hh,Fintype.card_coe] at hRate
  dsimp only
  rw [hazard_mean_masked_ordinal_rate,hazard_l1_masked_ordinal_rate]
  exact hRate

#print axioms fixed_count_clean_cut_masked_surplus_bias
end
end JSP960.CriticalQuery.FixedSample

