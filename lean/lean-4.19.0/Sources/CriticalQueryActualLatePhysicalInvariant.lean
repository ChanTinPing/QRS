module

public import CriticalQueryActualLiteralSignedDrive
public import CriticalQueryActualProcessedReplay
@[expose] public section

/-! The guard used by the actual signed drive is not an additional
stochastic hypothesis: all supported lifted prefixes satisfy it. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def literalLatePhysicalInvariant (G : SimpleGraph V) [DecidableRel G.Adj]
    (Wh : FixedRawHostWindow G) (T : CanonicalCursor V) (W : ℕ) (d : V)
    (h : List (IntegerAction W×OrderedArrival W V)) : Prop :=
  PairReplayLedger G T W d Wh.r Wh.cap h ∧ physicalExactQuota G T W Wh.r h ∧
  ordinalQueueSuffix (ordinalFromCounts (h.map Prod.fst)) (ordinalPopCount (h.map Prod.fst)) ∧
  physicalProcessedOrdinals G T W h

theorem actual_literal_late_physical_invariant_step
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (h : List (IntegerAction W×OrderedArrival W V)) (a : IntegerAction W) (z : OrderedArrival W V)
    (hi : literalLatePhysicalInvariant G Wh T W d h) (hK : h.length<Wh.K)
    (ha : 0<(cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
      (h.map Prod.fst)).mass a)
    (hz : 0<(orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h)) a).mass z) :
    literalLatePhysicalInvariant G Wh T W d ((a,z)::h) := by
  obtain ⟨hl,hInv,hQ,hPr⟩:=hi
  have hA := literal_reference_support_good Wh.r Wh.cap p hp hp1 (h.map Prod.fst) a ha
  have hFeas := pair_replay_ledger_forces_feasible G T W d Wh.r Wh.cap Wh.K Wh.Δ Wh.B 0 h a hl hA
    hK Wh.quota Wh.codegrees Wh.degrees Wh.enoughFresh (fun _=>Nat.cast_nonneg _) Wh.hostSize
  have hL' := (positive_fixed_count_advances_replay_ledger G T W d 0 ((Wh.K*Wh.B+Wh.K:ℕ):ℝ)
      Wh.r Wh.cap h a z hl hA hFeas hz).2
  refine ⟨hL',actual_physical_exact_quota_step G T W _ _ _ h a z hInv hFeas hz,?_,?_⟩
  · cases a with
    | none => exact actual_ordinal_queue_suffix_step _ _ _ none hQ hA
    | some k => exact actual_ordinal_queue_suffix_step _ _ _ (some k) hQ hA
  · exact physical_processed_ordinals_positive_step G T W d 0 ((Wh.K*Wh.B+Wh.K:ℕ):ℝ)
      Wh.r Wh.cap h a z hl hQ hPr hFeas hz

def alongLateLift (P : List (IntegerAction W×OrderedArrival W V)→Prop) :
    (n : ℕ)→List (IntegerAction W×OrderedArrival W V)→
      Path (IntegerAction W×OrderedArrival W V) n→Prop
  | 0,_,_ => True
  | n+1,h,w => P h ∧ alongLateLift P n (w.1::h) w.2

theorem actual_literal_late_physical_invariant_on_support
    (G : SimpleGraph V) [DecidableRel G.Adj] (Wh : FixedRawHostWindow G)
    (T : CanonicalCursor V) (W : ℕ) (d : V)
    (p : ℝ) (hp : 0<p) (hp1 : p<1)
    (n : ℕ) (h : List (IntegerAction W×OrderedArrival W V))
    (w : Path (IntegerAction W×OrderedArrival W V) n)
    (hi : literalLatePhysicalInvariant G Wh T W d h) (hK : h.length+n≤Wh.K)
    (hw : 0<(pathLaw (orderedLiftKernel G T W
      (cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r))) h n).mass w) :
    alongLateLift (fun j=>literalLateLiftGuard G Wh T W d j ∧
      ordinalQueueSuffix (ordinalFromCounts (j.map Prod.fst)) (ordinalPopCount (j.map Prod.fst)) ∧
      physicalProcessedOrdinals G T W j) n h w ∧
      literalLatePhysicalInvariant G Wh T W d (finalHistory n h w) := by
  let L : List (IntegerAction W)→FiniteLaw (IntegerAction W) :=
    cappedIntegerReference p hp hp1 Wh.cap (literalReferenceRemaining Wh.r)
  let K := orderedLiftKernel G T W L
  induction n generalizing h with
  | zero => exact ⟨True.intro,hi⟩
  | succ n ih =>
    have hLen : h.length<Wh.K := by omega
    change 0<(K h).mass w.1*(pathLaw K (w.1::h) n).mass w.2 at hw
    have hw1 := pos_of_mul_pos_left hw ((pathLaw K (w.1::h) n).nonneg _)
    have hw2 := pos_of_mul_pos_right hw ((K h).nonneg _)
    let M := orderedCursorUpdate G W (canonicalArrival (orderedFineCursor G T W h))
    change 0<(L (h.map Prod.fst)).mass w.1.1*(M w.1.1).mass w.1.2 at hw1
    have ha := pos_of_mul_pos_left hw1 ((M w.1.1).nonneg _)
    have hz := pos_of_mul_pos_right hw1 ((L (h.map Prod.fst)).nonneg _)
    have hi' := actual_literal_late_physical_invariant_step G Wh T W d p hp hp1 h w.1.1 w.1.2 hi hLen ha hz
    have hTail : (w.1::h).length+n≤Wh.K := by simp only [List.length_cons]; omega
    obtain ⟨hAlong,hLast⟩:=ih (w.1::h) w.2 hi' hTail hw2
    exact ⟨⟨⟨⟨hLen,hi.1,hi.2.1⟩,hi.2.2⟩,hAlong⟩,hLast⟩

#print axioms actual_literal_late_physical_invariant_on_support
end
end JSP960.CriticalQuery.FixedSample
