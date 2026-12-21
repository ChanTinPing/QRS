module

public import SATEnergyRetainedRootStream
public import SATEnergyActualIsolatedClock
@[expose] public section

/-!
# A kept physical child uses the same incoming hard state at a soft root

In either old or deleted world a soft root has no hard incoming hit of
either sign. Once an actual child half, its labels and its physical
address are kept, this determines the same downward hard recursion at
every descendant. Hence the entire surviving relay stream matches.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge

def InNamedBranch (a : HalfAddress) (l : TapeAddress) : Prop := ∃ k,l=a::k

theorem inNamedBranch_closed (a : HalfAddress) (l : TapeAddress) (c : HalfAddress)
    (h : InNamedBranch a l) : InNamedBranch a (l++[c]) := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨k++[c],rfl⟩

theorem actualSoftRoot_no_hits (w : RootClockWorld) (i : Fin 3)
    (hs : trueSoft w none i) (hl : completeLocalLegal (tripleMarkAt w.1.2 i) []) :
    ¬rootReceives w.1.2 i ∧ ∀ s,¬upwardHitFrom (tripleMarkAt w.1.2 i) [] s := by
  have hroot := softRoot_no_receivedWarning w i hs
  have hi : ¬sceneIncoming w.1 (i,[]) := by
    simpa [sceneIncoming,receivedWarning] using hroot
  change sceneHardMark w.1 (i,[]) = none at hs
  by_cases hw : warningRead (tripleMarkAt w.1.2 i) [] = true
  · simp [sceneHardMark,hw] at hs
  · have hf : completeLocalSafe (tripleMarkAt w.1.2 i) [] false := by
      simpa [sceneHardMark,hw,hi,upwardHitFrom] using hs
    have ht : completeLocalSafe (tripleMarkAt w.1.2 i) [] true :=
      by_contra fun hn => hw (hl.1.mpr ⟨hn,hf⟩)
    exact ⟨hroot,fun s => by cases s; exact fun h => h hf; exact fun h => h ht⟩

theorem actualSoftRoot_no_childIncoming (w : RootClockWorld) (i : Fin 3)
    (hs : trueSoft w none i) (hl : completeLocalLegal (tripleMarkAt w.1.2 i) []) (a : HalfAddress) :
    ¬sceneIncoming w.1 (i,[a]) := by
  have h := actualSoftRoot_no_hits w i hs hl
  unfold sceneIncoming
  change ¬receivedWarning (tripleMarkAt w.1.2 i) (rootReceives w.1.2 i) ([]++[a])
  rw [receivedWarning_snoc]
  cases a.1 <;> simp [childIncoming,receivedWarning,h.1,h.2 true,h.2 false]

structure KeptNamedBranch (w z : RootClockWorld) (i : Fin 3) (a : HalfAddress) : Prop where
  bare : wholeChild a (tripleBareAt w.1.1 i) = wholeChild a (tripleBareAt z.1.1 i)
  matchedW : bareFromHistory (tripleMarkAt w.1.2 i) = tripleBareAt w.1.1 i
  matchedZ : bareFromHistory (tripleMarkAt z.1.2 i) = tripleBareAt z.1.1 i
  mark : ∀ l,warningRead (tripleMarkAt w.1.2 i) (a::l) = warningRead (tripleMarkAt z.1.2 i) (a::l)
  rows : ∀ l,w.2.1 (i,a::l) = z.2.1 (i,a::l)
  fallback : ∀ l,w.2.2 (i,a::l) = z.2.2 (i,a::l)
  existsW : a.2.1 < (actualArm (tripleBareAt w.1.1 i) a.1).1
  existsZ : a.2.1 < (actualArm (tripleBareAt z.1.1 i) a.1).1

namespace KeptNamedBranch

variable {w z : RootClockWorld} {i : Fin 3} {a : HalfAddress} (h : KeptNamedBranch w z i a)
include h

theorem localSafe (l : TapeAddress) (s : Bool) :
    completeLocalSafe (tripleMarkAt w.1.2 i) (a::l) s =
      completeLocalSafe (tripleMarkAt z.1.2 i) (a::l) s := by
  unfold completeLocalSafe
  change (∀ j : ℕ,j < (actualArm (walkHalves
    (wholeChild a (bareFromHistory (tripleMarkAt w.1.2 i))) l) s).1 → _) = _
  rw [h.matchedW]
  have hb : walkHalves ((tripleMarkAt z.1.2 i) 0).1 (a::l) =
      walkHalves (wholeChild a (tripleBareAt w.1.1 i)) l := by
    change walkHalves (wholeChild a (bareFromHistory (tripleMarkAt z.1.2 i))) l = _
    rw [h.matchedZ,h.bare]
  rw [hb]
  simp only [List.cons_append,h.mark]

theorem received (base : sceneIncoming w.1 (i,[a]) = sceneIncoming z.1 (i,[a])) (l : TapeAddress) :
    sceneIncoming w.1 (i,a::l) = sceneIncoming z.1 (i,a::l) := by
  induction l using List.reverseRecOn with
  | nil => exact base
  | append_singleton l c ih =>
    have hStep (u : RootClockWorld) :
        sceneIncoming u.1 (i,a::(l++[c])) =
          childIncoming (tripleMarkAt u.1.2 i) (a::l) (sceneIncoming u.1 (i,a::l)) c := by
      unfold sceneIncoming
      exact receivedWarning_snoc _ _ (a::l) c
    rw [hStep w,hStep z,ih]
    unfold childIncoming upwardHitFrom
    simp only [h.localSafe,h.mark,List.cons_append]

theorem regionAgrees (base : sceneIncoming w.1 (i,[a]) = sceneIncoming z.1 (i,[a])) :
    ClockRegionAgrees w z i (InNamedBranch a) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨j,b⟩ hji ⟨l,rfl⟩
    change j=i at hji
    subst j
    unfold sceneHardMark
    rw [h.mark l,h.received base l]
    unfold upwardHitFrom
    rw [h.localSafe l false]
  · rintro ⟨j,b⟩ s k hji ⟨l,rfl⟩
    change j=i at hji
    subst j
    unfold rootClauseExists rootVariableExists rootChildCount
    simp only [List.length_cons,cons_mem_boundedAddresses,walkHalves,h.existsW,h.existsZ,h.bare,true_and]
  · rintro ⟨j,b⟩ hji ⟨l,rfl⟩
    change j=i at hji
    subst j
    exact h.rows l
  · rintro ⟨j,b⟩ hji ⟨l,rfl⟩
    change j=i at hji
    subst j
    exact h.fallback l
end KeptNamedBranch

theorem actualKeptRootClause_stream {w z : RootClockWorld} {i : Fin 3} {s : Bool} {n : ℕ}
    (hw : trueSoft w none i) (hz : trueSoft z none i)
    (hW : completeLocalLegal (tripleMarkAt w.1.2 i) [])
    (hZ : completeLocalLegal (tripleMarkAt z.1.2 i) [])
    (keep : ∀ b,KeptNamedBranch w z i (s,n,b))
    (L r : ℕ) (hr : r<L) :
    actualClockHistory w L (some ((i,[]),s,n),0) r =
      actualClockHistory z L (some ((i,[]),s,n),0) r := by
  let U : TapeAddress → Prop := fun l => ∃ b,InNamedBranch (s,n,b) l
  have hU : ∀ l c,U l → U (l++[c]) := fun l c ⟨b,h⟩ => ⟨b,inNamedBranch_closed _ l c h⟩
  have hB (b : Bool) : ClockRegionAgrees w z i (InNamedBranch (s,n,b)) :=
    (keep b).regionAgrees (propext ⟨fun h => (actualSoftRoot_no_childIncoming w i hw hW _ h).elim,
      fun h => (actualSoftRoot_no_childIncoming z i hz hZ _ h).elim⟩)
  have h : ClockRegionAgrees w z i U := by
    refine ⟨?_,?_,?_,?_⟩
    · exact fun v hi ⟨b,hv⟩ => (hB b).marks v hi hv
    · exact fun v s k hi ⟨b,hv⟩ => (hB b).clauses v s k hi hv
    · exact fun v hi ⟨b,hv⟩ => (hB b).rows v hi hv
    · exact fun v hi ⟨b,hv⟩ => (hB b).fallback v hi hv
  let c : PhysicalRootClause := some ((i,[]),s,n)
  have hp (j : Fin 3) (hj : j ≠ 0) :
      (namedRootPort c j).1.1 = i ∧ U (namedRootPort c j).1.2 := by
    have he : j.val ≠ 0 := fun h => hj (Fin.ext h)
    refine ⟨namedRootPort_same_half (i,[]) s n j,⟨decide (j.val=2),[] ,?_⟩⟩
    simp [c,namedRootPort,he]
  have hmarks (j : Fin 3) : sceneHardMark w.1 (namedRootPort c j).1 =
      sceneHardMark z.1 (namedRootPort c j).1 := by
    by_cases hj : j=0
    · subst j
      exact hw.trans hz.symm
    · exact h.marks _ (hp j hj).1 (hp j hj).2
  refine retainedClause_clockStream hU h (i,[]) s n rfl ?_ hmarks (fun j hj => (hp j hj).2) L r hr
  unfold rootClauseExists rootChildCount rootVariableExists
  simp only [walkHalves,nil_mem_boundedAddresses,true_and]
  exact propext ⟨fun _ => (keep false).existsZ,fun _ => (keep false).existsW⟩

#print axioms actualSoftRoot_no_hits
#print axioms KeptNamedBranch.regionAgrees
#print axioms actualKeptRootClause_stream
end Response.SATModel.EnergyBridge
