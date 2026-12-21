module

public import CriticalQueryActualOldHostLossWitness
public import CriticalQueryActualProcessedReplay
@[expose] public section

/-! The old-history loss bound is now a nonasymptotic theorem for
the actual count-driven label law. Its assumptions are just physical
host feasibility, initial uniform population, and the mixing radius. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem old_square_rhs_mono {x y E P2 P3 B : ℝ}
    (hx : 0≤x) (hxy : x≤y) (he : 0≤E) (h2 : 0≤P2) (h3 : 0≤P3) (hb : 0≤B) :
    x^5*E^2+x^3*P3*B*E+x^2*P2*B^2≤y^5*E^2+y^3*P3*B*E+y^2*P2*B^2 := by
  gcongr

set_option maxHeartbeats 800000 in
theorem actual_empty_replay_old_host_square_bound
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (W : ℕ) (d : V) (hr : Wh.r≤(univ : Finset V).card)
    (n : ℕ) (a : Path (IntegerAction W) n) (hLen : n≤Wh.K)
    (hAct : ordinalCountScriptGood Wh.cap n [] a)
    (hHalfRoot : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V)
    (hHalfChild : ∀ w,2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G w).card)
    (m : ℕ) (hMix : (FixedRawHostWindow.ω G Wh)^m*(2*(Fintype.card V:ℝ))≤1) :
    let A := ordinalFromCounts (finalHistory n [] a)
    let Q := orderedFixedReferenceCounts G (initCanonical univ Wh.r hr) W n [] a
    let E := actualIsolatedTripleRate (V:=V) Wh.Δ Wh.B (10*(m+1))
    let C := ((2:ℝ)^m*4)^(10*(m+1))
    let loss := fun w (i : Fin A.known)=>
      let L := chronologicalOrderedBirths (finalHistory n [] (zipCountLabels n a w))
      (TrueChronology.oldHistoryLoss G univ (L.take i.val).toFinset (L.getD i.val d):ℝ)
    let K0 : ℝ := n*(Wh.cap+1)
    pathMean Q (fun w=>∑ i,loss w i^2)≤
      C*(K0^5*E^2+
        K0^3*(fivePatternFactor Wh.cap m 3:ℝ)*Wh.B*E+
        K0^2*(fivePatternFactor Wh.cap m 2:ℝ)*(Wh.B:ℝ)^2) := by
  let A := ordinalFromCounts (finalHistory n [] a)
  let T := initCanonical (univ : Finset V) Wh.r hr
  let Q := orderedFixedReferenceCounts G T W n [] a
  let E := actualIsolatedTripleRate (V:=V) Wh.Δ Wh.B (10*(m+1))
  let C := ((2:ℝ)^m*4)^(10*(m+1))
  let L (w : Path (OrderedArrival W V) n) := chronologicalOrderedBirths (finalHistory n [] (zipCountLabels n a w))
  let loss := fun w (i : Fin A.known)=>
    (TrueChronology.oldHistoryLoss G univ ((L w).take i.val).toFinset ((L w).getD i.val d):ℝ)
  have hStructural := actual_empty_count_script_structural_cap Wh.cap n a hAct
  have hCap : ordinalCapInvariant A Wh.cap := hStructural.1
  have hInit := pair_replay_initial_full_host G W d Wh.r Wh.cap hr
  have hRoom : ([] : List (IntegerAction W×OrderedArrival W V)).length+n≤Wh.K := by simpa using hLen
  have hLoss (w : Path (OrderedArrival W V) n) (hw : 0<Q.mass w) (i : Fin A.known) :
      0≤loss w i ∧ loss w i≤oldOrdinalTripleCharge G (L w) d id (ordinalPast A) i := by
    have hh : physicalProcessedOrdinals G T W [] := ⟨List.nodup_nil,rfl⟩
    have hQ : ordinalQueueSuffix (ordinalFromCounts ([] : List (IntegerAction W))) 0 := by
      simp [ordinalQueueSuffix,ordinalFromCounts]
    have hEnd := supported_count_replay_has_physical_processed_prefix G Wh T W d n [] a w hInit
      hRoom hAct hQ hh hw
    have he := (good_fixed_counts_certify_every_physical_atom G T W d Wh.r Wh.cap Wh.K Wh.Δ Wh.B 0
      Wh.quota Wh.codegrees Wh.degrees Wh.enoughFresh (fun _=>Nat.cast_nonneg _) Wh.hostSize
      n [] a w hInit hRoom hAct hw).2.aligned.1
    rw [finalHistory_zipped_counts] at he
    exact ⟨Nat.cast_nonneg _,host_old_loss_le_distinct_ordinal_triples G (L w) hEnd.1 d A he i⟩
  have H := actual_frozen_old_overlap_square_bound (A:=A) (I:=Fin A.known) G Wh T W d [] n a hInit hRoom hAct hHalfRoot hHalfChild
    rfl rfl hCap m hMix id (ordinalPast A) Function.injective_id loss hLoss
  dsimp only at H
  change pathMean Q (fun w=>∑ i,loss w i^2)≤_
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0≤C)
  have hs : (A.known:ℝ)≤(n:ℝ)*(Wh.cap+1) := by exact_mod_cast hStructural.2
  have hE : 0≤E := by dsimp [E,actualIsolatedTripleRate]; positivity
  exact old_square_rhs_mono (Nat.cast_nonneg (α:=ℝ) A.known) hs hE
    (Nat.cast_nonneg (fivePatternFactor Wh.cap m 2))
    (Nat.cast_nonneg (fivePatternFactor Wh.cap m 3)) (Nat.cast_nonneg Wh.B)

#print axioms actual_empty_replay_old_host_square_bound
end
end JSP960.CriticalQuery.FixedSample
