module

public import CriticalQueryActualLiftedPositiveHostScore
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem actual_empty_replay_one_ordinal_host_mean
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (W : ℕ) (d : V) (hr : Wh.r≤(univ : Finset V).card)
    (n : ℕ) (a : Path (IntegerAction W) n) (hLen : n≤Wh.K)
    (hAct : ordinalCountScriptGood Wh.cap n [] a)
    (hHalfRoot : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V)
    (hHalfChild : ∀ w,2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G w).card)
    (m : ℕ) (hMix : (FixedRawHostWindow.ω G Wh)^m*(2*(Fintype.card V:ℝ))≤1)
    (f : V→ℝ) (hf : ∀ w,0≤f w)
    (i : Fin (ordinalFromCounts (finalHistory n [] a)).known) :
    let T := initCanonical (univ : Finset V) Wh.r hr
    let Q := orderedFixedReferenceCounts G T W n [] a
    let L := fun w=>chronologicalOrderedBirths (finalHistory n [] (zipCountLabels n a w))
    pathMean Q (fun w=>f ((L w).getD i.val d))≤
      oneOrdinalScoreFactor m*((∑ v,f v)/(Fintype.card V:ℝ)) := by
  classical
  let A := ordinalFromCounts (finalHistory n [] a)
  let T := initCanonical (univ : Finset V) Wh.r hr
  let Q := orderedFixedReferenceCounts G T W n [] a
  let L (w : Path (OrderedArrival W V) n) := chronologicalOrderedBirths (finalHistory n [] (zipCountLabels n a w))
  let hA : ordinalInvariant A := ordinal_from_counts_invariant _
  let S : Finset (Fin A.known) := {i}
  let j : ↥S := ⟨i,mem_singleton_self _⟩
  have hh := actual_stencil_lifted_score_one_mark (hA:=hA) (m:=m) G Wh T W d [] n a
    (pair_replay_initial_full_host G W d Wh.r Wh.cap hr) (by simpa using hLen) hAct hHalfRoot hHalfChild
    rfl rfl hMix j f hf
  dsimp only at hh
  have hs : S.card=1 := card_singleton i
  rw [hs] at hh
  change pathMean Q (fun w=>f ((L w).getD i.val d)) ≤ _ at hh
  change pathMean Q _≤_
  dsimp only [oneOrdinalScoreFactor]
  exact hh.trans_eq (by ring)

#print axioms actual_empty_replay_one_ordinal_host_mean
end
end JSP960.CriticalQuery.FixedSample

