module

public import CriticalQueryActualStencilFarTriple
public import CriticalQueryActualOldHostLossWitness
public import CriticalQueryActualProcessedReplay
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def frozenLiteralTripleBudget (G : SimpleGraph V) [DecidableRel G.Adj]
    (Wh : FixedRawHostWindow G) (m : ℕ) : ℝ :=
  (((2:ℝ)^m*4)^(6*(m+1)))*((4^(6*(m+1))/(Fintype.card V:ℝ))*((Wh.Δ:ℝ)*Wh.B))

/-- The actual physical ordered triple, not a product-of-rows
surrogate. A fixed separated pair is sufficient even though the third
ordinal is an arbitrarily chosen earlier processed position. -/
theorem fixed_count_literal_far_triple_mean
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) (n : ℕ) (a : Path (IntegerAction W) n)
    (hL : PairReplayLedger G T W d Wh.r Wh.cap h)
    (hLen : h.length+n≤Wh.K)
    (hAct : ordinalCountScriptGood Wh.cap n (h.map Prod.fst) a)
    (hHalfRoot : 2*(Wh.K*Wh.Δ+Wh.K)≤Fintype.card V)
    (hHalfChild : ∀ w,2*(Wh.K*Wh.B+Wh.K+Wh.cap)≤(neighbors G w).card)
    (hNoEarlier : (chronologicalOrderedBirths h).length=0)
    (m : ℕ) (hMix : (FixedRawHostWindow.ω G Wh)^m*(2*(Fintype.card V:ℝ))≤1)
    (x y z : Fin (ordinalFromCounts (finalHistory n (h.map Prod.fst) a)).known)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z)
    (hFar : y.val∉ordinalClosedBall (ordinalFromCounts (finalHistory n (h.map Prod.fst) a)) (12*(m+1)) x.val)
    (hPhys : ∀ b : Path (OrderedArrival W V) n,
      0<(orderedFixedReferenceCounts G T W n h a).mass b→
      let L := chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a b))
      (ordinalFromCounts (finalHistory n (h.map Prod.fst) a)).known=L.length ∧ L.Nodup) :
    let Q := orderedFixedReferenceCounts G T W n h a
    let labels := fun b=>chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a b))
    pathMean Q (fun b=>(tripleCodegree G ((labels b).getD x.val d)
      ((labels b).getD y.val d) ((labels b).getD z.val d):ℝ))≤frozenLiteralTripleBudget G Wh m := by
  classical
  let F := ordinalFromCounts (finalHistory n (h.map Prod.fst) a)
  let S : Finset (Fin F.known) := {x,y,z}
  let X : ↥S := ⟨x,by simp [S]⟩
  let Y : ↥S := ⟨y,by simp [S]⟩
  let Z : ↥S := ⟨z,by simp [S]⟩
  let hF := ordinal_from_counts_invariant (finalHistory n (h.map Prod.fst) a)
  have hS : S.card=3 := by
    have hNot : x∉({y,z}:Finset (Fin F.known)) := by simp [hxy,hxz]
    have hNot' : y∉({z}:Finset (Fin F.known)) := by simp [hyz]
    exact (by rw [show S=insert x (insert y {z}) from rfl,card_insert_of_notMem hNot,
      card_insert_of_notMem hNot',card_singleton])
  have hSep : Y.val.val∉ordinalClosedBall F (4*S.card*(m+1)) X.val.val := by
    rw [hS]
    exact hFar
  have hh := actual_frozen_triple_codegree_far_charge (A:=F) (hA:=hF) (m:=m) (S:=S)
    G Wh T W d h n a hL hLen hAct hHalfRoot hHalfChild hNoEarlier rfl hMix X Y Z hSep
  let Q := orderedFixedReferenceCounts G T W n h a
  let labels := fun b=>chronologicalOrderedBirths (finalHistory n h (zipCountLabels n a b))
  change pathMean Q (fun b=>distinctTriplePayoff G ((labels b).getD x.val d)
    ((labels b).getD y.val d) ((labels b).getD z.val d))≤_ at hh
  rw [hS] at hh
  have he : pathMean Q (fun b=>(tripleCodegree G ((labels b).getD x.val d)
      ((labels b).getD y.val d) ((labels b).getD z.val d):ℝ))=
    pathMean Q (fun b=>distinctTriplePayoff G ((labels b).getD x.val d)
      ((labels b).getD y.val d) ((labels b).getD z.val d)) := by
    apply mean_congr_positive_atom
    intro b hb
    obtain ⟨hLength,hNodup⟩:=hPhys b hb
    let e := labelsOrdinalEmbedding (labels b) hNodup d F hLength
    symm
    change distinctTriplePayoff G (e x) (e y) (e z)=(tripleCodegree G (e x) (e y) (e z):ℝ)
    exact ite_eq_left ⟨fun h=>hxy (e.injective h),fun h=>hxz (e.injective h),fun h=>hyz (e.injective h)⟩
  change pathMean Q _≤_
  rw [he]
  exact hh

#print axioms fixed_count_literal_far_triple_mean
end
end JSP960.CriticalQuery.FixedSample

