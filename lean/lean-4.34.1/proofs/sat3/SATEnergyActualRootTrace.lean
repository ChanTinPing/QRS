module

public import SATEnergyActualRelayExact
@[expose] public section

/-!
# Direct finite root trace on the two lists of actual child reports

At a physically soft root, both directional request streams can be
read directly by scanning opposite-signed child pairs. This statement
preserves the entire actual first-clock history and isolates the only
calculation relevant to later list permutation and sign reflection.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge

theorem rootRequest_split_direction (w : RootClockWorld) (i : Fin 3) (L r : ℕ) (b : Bool) :
    trueCavityReq w (actualClockHistory w L) none i r b ↔
      trueProposal w (i,[]) r b ∨
        ∃ j : Fin (actualArm (tripleBareAt w.1.1 i) (!b)).1,
          actualClockHistory w L (some ((i,[]),!b,j.val),0) r := by
  constructor
  · rintro (hp|⟨e,he,hf⟩)
    · exact Or.inl hp
    · have hparent : namedParentClause (namedRootPort none i).1 = none := rfl
      obtain ⟨v,s,n,hcl,_,hj⟩ := makesValue_from_up e (none,i) b hparent he
      have hv1 : (namedRootPort e.1 e.2).1 = (i,[]) := he.2.1
      have he0 : e.2=0 := Fin.ext hj
      rw [hcl,he0] at hv1
      have hv : v=(i,[]) := by simpa only [namedRootPort,Fin.val_zero,ite_true] using hv1
      subst v
      have hsg : (namedRootPort e.1 e.2).2 = b := he.2.2
      rw [hcl,he0] at hsg
      have hs : s= !b := by cases s <;> cases b <;> simp [namedRootPort] at hsg ⊢
      subst s
      have heq : e = (some ((i,[]),!b,n),0) := Prod.ext hcl he0
      rw [heq] at hf
      have hex : rootClauseExists w.1.1 (some ((i,[]),!b,n)) := by
        by_contra hc
        exact absentClause_clockStream w _ 0 hc L r hf
      exact Or.inr ⟨⟨n,hex.2⟩,hf⟩
  · rintro (hp|⟨j,hf⟩)
    · exact Or.inl hp
    · apply Or.inr
      refine ⟨(some ((i,[]),!b,j.val),0),?_,hf⟩
      simp [makesValue,namedRootPort,frameBit]

def directRootTrace (p : WholeHalf) (r : ChildHistoryFamily p) (Z : HalfClockLabels)
    (i : Fin 3) : BinaryRequests :=
  fun t b => (Z.1 [] t).1 = some b ∨
    ∃ j : Fin (actualArm p (!b)).1,∃ d,
      actualChildInput p r Z (starChildAt p (!b) j d) ∈ actualAskEvent i t false ∧
      actualChildInput p r Z (starChildAt p (!b) j (!d)) ∈ actualBootFalseEvent i t

theorem actualStar_directRootTrace (p : WholeHalf) (r : ChildHistoryFamily p) (Z : HalfClockLabels)
    (i : Fin 3) (hs : trueSoft (starClockWorld i p r Z) none i)
    (hb : ∀ c d,(r c d).1 = indexedPhysicalHalf p c) (L t : ℕ) (ht : t<L) (b : Bool) :
    let w := starClockWorld i p r Z
    trueCavityReq w (actualClockHistory w L) none i t b ↔ directRootTrace p r Z i t b := by
  dsimp only
  rw [rootRequest_split_direction]
  have hbare := starClockWorld_own_bare i p r Z
  have hOwn : trueProposal (starClockWorld i p r Z) (i,[]) t b ↔
      (Z.1 [] t).1 = some b := by simp [trueProposal,starClockWorld,isolateClockHalf]
  rw [hOwn]
  let w := starClockWorld i p r Z
  let p' := tripleBareAt w.1.1 i
  have hcount : (actualArm p' (!b)).1 = (actualArm p (!b)).1 := congrArg (fun x => (actualArm x (!b)).1) hbare
  have hB (n : ℕ) :
      actualClockHistory w L (some ((i,[]),!b,n),0) t =
        actualClockHistory w (t+1) (some ((i,[]),!b,n),0) t :=
    actualClockHistory_frozen w (t+1) L (Nat.succ_le_of_lt ht) _ _ (Nat.lt_succ_self t)
  unfold directRootTrace
  constructor
  · rintro (hh|⟨j,hj⟩)
    · exact Or.inl hh
    · let k : Fin (actualArm p (!b)).1 := Fin.cast hcount j
      have hr : actualClockHistory w (t+1) (some ((i,[]),!b,k.val),0) t := by
        change actualClockHistory w (t+1) (some ((i,[]),!b,j.val),0) t
        rwa [← hB]
      exact Or.inr ⟨k,(starRelay_exact p r Z i (!b) k t hs (fun d e => hb _ e)).mp hr⟩
  · rintro (hh|⟨k,hk⟩)
    · exact Or.inl hh
    · let j : Fin (actualArm p' (!b)).1 := Fin.cast hcount.symm k
      have he := (starRelay_exact p r Z i (!b) k t hs (fun d e => hb _ e)).mpr hk
      refine Or.inr ⟨j,?_⟩
      exact (hB k.val).symm ▸ he

theorem actualStar_directFirstClock (p : WholeHalf) (r : ChildHistoryFamily p) (Z : HalfClockLabels)
    (i : Fin 3) (hs : trueSoft (starClockWorld i p r Z) none i)
    (hb : ∀ c d,(r c d).1 = indexedPhysicalHalf p c) (L : ℕ) :
    isolatedClock i L (p,assembledHalf p r,Z) = firstClock L (directRootTrace p r Z i) := by
  unfold isolatedClock
  apply firstClock_congr_prefix
  intro t ht b
  exact propext (actualStar_directRootTrace p r Z i hs hb L t ht b)

#print axioms actualStar_directRootTrace
#print axioms actualStar_directFirstClock
end Response.SATModel.EnergyBridge
