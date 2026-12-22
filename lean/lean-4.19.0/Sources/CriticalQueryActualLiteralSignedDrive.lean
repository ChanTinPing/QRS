module

public import CriticalQueryActualAlignedLateRow
public import CriticalQueryActualAdaptiveSignedBias
@[expose] public section

/-! All conditional score MGFs now apply to the literal varying-count
reference, under the actual past ledger. No conditioned future-count
hypothesis appears in this sequential driving bound. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]

def literalLateLiftGuard (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V) (h : List (IntegerAction W×OrderedArrival W V)) : Prop :=
  h.length<Wh.K ∧ PairReplayLedger G T W d Wh.r Wh.cap h ∧ physicalExactQuota G T W Wh.r h

theorem actual_literal_lift_batch_good
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V) (hW : Wh.Δ≤W+2)
    (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (h : List (IntegerAction W×OrderedArrival W V))
    (hGood : literalLateLiftGuard G Wh T W d h) :
    liftedBatchGood G W Wh.cap (canonicalArrival (orderedFineCursor G T W h))
      (cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r) (h.map Prod.fst)) := by
  let S := orderedFineCursor G T W h
  have hl := hGood.2.1
  have hq := hGood.2.2
  have hRef := actual_physical_exact_quota_matches_reference G T W d h Wh.r Wh.cap hl hq
  change literalReferenceRemaining Wh.r (h.map Prod.fst)=
    (if S.state.queue.current=[] then none else some S.quota) at hRef
  change liftedBatchGood G W Wh.cap (canonicalArrival S) _
  cases hs : S.state.queue.current with
  | nil =>
    by_cases hR : S.state.unseen.Nonempty ∧ 0<S.quota <;>
      simp [canonicalArrival,hs,hR,liftedBatchGood]
  | cons x xs =>
    have hh : literalReferenceRemaining Wh.r (h.map Prod.fst)=some S.quota := by
      simpa only [hs,List.cons_ne_nil,ite_false] using hRef
    have hCap : (hostHits G x S.state.unseen).card≤W+2 :=
      ((card_le_card (filter_subset_filter _ (subset_univ _) :
         hostHits G x S.state.unseen ⊆ neighbors G x)).trans (Wh.degrees x)).trans hW
    simp only [canonicalArrival,hs,liftedBatchGood]
    refine ⟨hCap,?_⟩
    intro a ha
    have hAction := literal_reference_support_good Wh.r Wh.cap p hp hp1 (h.map Prod.fst) a ha
    simp only [cappedIntegerReference,hh] at ha
    obtain ⟨k,rfl,hk⟩:=bounded_iid_births_support p hp.le hp1.le _ W Wh.cap _ a ha
    have hF := pair_replay_ledger_forces_feasible G T W d Wh.r Wh.cap Wh.K Wh.Δ Wh.B 0 h (some k)
      hl hAction hGood.1 Wh.quota Wh.codegrees Wh.degrees Wh.enoughFresh (fun _=>Nat.cast_nonneg _) Wh.hostSize
    change ordinalCountFeasible G S (some k) 0 _ at hF
    simp only [ordinalCountFeasible,hs] at hF
    exact ⟨⟨k,rfl,hF.1,hF.2.1,hF.2.2.1⟩,hk⟩

theorem actual_literal_lift_guarded_signed_drive
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V) (hW : Wh.Δ≤W+2)
    (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (f : I→V→ℝ) (check : I→ℕ→Bool) (b R ℓ : ℝ)
    (hb : 0<b) (hC : 0<Wh.cap) (hR : 0<R) (hℓ : 0≤ℓ) (hℓR : ℓ≤R) (n j : ℕ)
    (h : List (IntegerAction W×OrderedArrival W V))
    (hcnt : ∀ i,(selectedCount (check i) n j:ℝ)≤R) (hf : ∀ i x,|f i x|≤b) :
    let L := cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
    haveI : DecidablePred (literalLateLiftGuard G Wh T W d) := Classical.decPred _
    eventMass (pathLaw (orderedLiftKernel G T W L) h n)
      (fun w=>∃ i,intervalThreshold ((Wh.cap:ℝ)*b) 1 R ℓ≤
        score (orderedGuardedPhysicalScore G T W (f i) L (literalLateLiftGuard G Wh T W d))
          (check i) n j h w)≤
      (Fintype.card I:ℝ)*Real.exp (-ℓ) := by
  classical
  exact simultaneous_ordered_lift_signed_drive G T W Wh.cap f _ _ check b R ℓ hb hC hR hℓ hℓR
    n j h hcnt hf (fun t ht=>actual_literal_lift_batch_good G Wh T W d hW p hp hp1 t ht)

#print axioms actual_literal_lift_guarded_signed_drive
end
end JSP960.CriticalQuery.FixedSample
