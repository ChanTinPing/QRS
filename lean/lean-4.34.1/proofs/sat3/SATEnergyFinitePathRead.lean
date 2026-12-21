module

public import SATEnergyClockFiniteRead
@[expose] public section

/-!
# A finite path budget turns each synchronous round into a finite read

We keep the least closure and its physical predecessors; only the
maximal search length is capped. Unbounded rounds are recovered by
monotone path witnesses at a fixed earlier history. The dependence
on earlier rounds need not be monotone.
-/
noncomputable section
open scoped Classical
open Finset Filter
namespace Response.SATModel.EnergyBridge

def physicalRoundPath (w : RootClockWorld) (H : ActualHistory) (r : ℕ) (m : ℕ) (e : ActualRootPort) : Prop :=
  pathSupports (trueRoundSeed w H r) (trueRoundFollow w H r) m e

theorem boundedPath_is_physical (w : RootClockWorld) (H : ActualHistory) (r m : ℕ) (e : ActualRootPort)
    (h : physicalRoundPath w H r m e) : rootClauseExists w.1.1 e.1 :=
  trueRound_is_physical _ _ _ _ ((trueRound_no_invented_requests w H r e).mpr ⟨m,h⟩)

def actualPathPredecessors (w : RootClockWorld) (e : ActualRootPort) : Finset ActualRootPort :=
  Finset.univ.biUnion (fun k : Fin 3 => actualIncidentPorts w.1.1 (namedRootPort e.1 k).1)

theorem boundedPath_exact_step (w : RootClockWorld) (H : ActualHistory) (r m : ℕ) (e : ActualRootPort) :
    physicalRoundPath w H r (m+1) e ↔ trueRoundSeed w H r e ∨
      ∃ v ∈ actualPathPredecessors w e,physicalRoundPath w H r m v ∧ trueRoundFollow w H r v e := by
  constructor
  · rintro (hs|⟨v,hv,⟨k,hk,hl⟩⟩)
    · exact Or.inl hs
    · have hd := actualIncidentPorts_contains _ _ _ (boundedPath_is_physical _ _ _ _ _ hv) hl.2.1
      exact Or.inr ⟨v,Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,hd⟩,hv,⟨k,hk,hl⟩⟩
  · rintro (hs|⟨v,_,hv,he⟩)
    · exact Or.inl hs
    · exact Or.inr ⟨v,hv,he⟩

namespace ClockFiniteRead
variable {w : RootClockWorld}

theorem readHelper (r : ℕ) (dst : ActualRootPort) (k : Fin 3) :
    ClockFiniteRead w (fun H => helperReady w H r dst k) := by
  let f := fun H j => firstClock r (trueCavityReq w H dst.1 j)
  let g := fun H j => clockBit r (trueCavityReq w H dst.1 j) (trueTie w dst.1 j) (trueFallback w dst.1 j)
  have hC (j : Fin 3) : ClockFiniteRead w (fun H => f H j) :=
    readFirstClock (fun H => trueCavityReq w H dst.1 j) r (fun t b => readCavityReq (dst.1,j) t.val b)
  have hB (j : Fin 3) : ClockFiniteRead w (fun H => g H j) :=
    readClockBit (fun H => trueCavityReq w H dst.1 j) r (trueTie w dst.1 j) (trueFallback w dst.1 j)
      (fun t b => readCavityReq (dst.1,j) t.val b)
  have hF := composeFinite hC id
  have hG := composeFinite hB id
  exact composeTwo hF hG (fun time value =>
    rootClauseExists w.1.1 dst.1 ∧ trueNoHard w dst.1 ∧ trueSoft w dst.1 dst.2 ∧
    k ≠ dst.2 ∧ trueSoft w dst.1 k ∧ time k = r ∧
      ∀ l,l ≠ k → l ≠ dst.2 → trueSoft w dst.1 l → time l < r ∧ value l = false)

theorem readSeed (r : ℕ) (e : ActualRootPort) :
    ClockFiniteRead w (fun H => trueRoundSeed w H r e) :=
  composeFinite (fun k => readHelper r e k) (fun ready =>
    ∃ k,ready k ∧ trueProposal w (namedRootPort e.1 k).1 r (frameBit (namedRootPort e.1 k).2 false))

theorem readFollow (r : ℕ) (v e : ActualRootPort) :
    ClockFiniteRead w (fun H => trueRoundFollow w H r v e) :=
  composeFinite (fun k => readHelper r e k) (fun ready => ∃ k,ready k ∧ makesValue v (e.1,k) false)

theorem readBoundedPath (r m : ℕ) (e : ActualRootPort) :
    ClockFiniteRead w (fun H => physicalRoundPath w H r m e) := by
  induction m generalizing e with
  | zero => exact ClockFiniteRead.const False
  | succ m ih =>
    let I := {v // v ∈ actualPathPredecessors w e}
    have hI : Fintype I := by unfold I; infer_instance
    let _ : Fintype I := hI
    have hP (v : I) : ClockFiniteRead w (fun H => physicalRoundPath w H r m v.1 ∧ trueRoundFollow w H r v.1 e) :=
      composeTwo (ih v.val) (readFollow r v.val e) And
    have hG := composeTwo (readSeed r e) (composeFinite hP (fun out => ∃ v,out v)) Or
    have he (H : ActualHistory) :
        physicalRoundPath w H r (m+1) e =
          (trueRoundSeed w H r e ∨ ∃ v : I,physicalRoundPath w H r m v.val ∧ trueRoundFollow w H r v.val e) := by
      apply propext
      rw [boundedPath_exact_step]
      exact or_congr Iff.rfl (by
        constructor
        · rintro ⟨v,hv,hp,hf⟩
          exact ⟨⟨v,hv⟩,hp,hf⟩
        · rintro ⟨⟨v,hv⟩,hp,hf⟩
          exact ⟨v,hv,hp,hf⟩)
    rw [funext he]
    exact hG

end ClockFiniteRead

theorem pathSupports_mono_depth {I : Type*} (seed : I → Prop) (follow : I → I → Prop)
    (a b : ℕ) (h : a≤b) : ∀ i,pathSupports seed follow a i → pathSupports seed follow b i := by
  have hs (n : ℕ) : ∀ i,pathSupports seed follow n i → pathSupports seed follow (n+1) i := by
    induction n with
    | zero => exact fun _ h => h.elim
    | succ n ih =>
      rintro i (h|⟨j,hj,hji⟩)
      · exact Or.inl h
      · exact Or.inr ⟨j,ih j hj,hji⟩
  induction b,h using Nat.le_induction with
  | base => exact fun _ h => h
  | succ b _ ih => exact fun i h => hs b i (ih i h)

theorem boundedPath_eventually_exact (w : RootClockWorld) (H : ActualHistory) (r : ℕ) (e : ActualRootPort) :
    ∀ᶠ m in Filter.atTop,physicalRoundPath w H r m e = trueRound w H r e := by
  by_cases h : trueRound w H r e
  · obtain ⟨m,hm⟩ := (trueRound_no_invented_requests w H r e).mp h
    refine (eventually_ge_atTop m).mono (fun n hn => propext ⟨fun _ => h,fun _ => ?_⟩)
    exact pathSupports_mono_depth _ _ m n hn e hm
  · exact Eventually.of_forall (fun m => propext ⟨fun hm => (h ((trueRound_no_invented_requests w H r e).mpr ⟨m,hm⟩)).elim,
      fun hx => (h hx).elim⟩)

#print axioms ClockFiniteRead.readBoundedPath
#print axioms boundedPath_eventually_exact
end Response.SATModel.EnergyBridge
