module

public import SATEnergyActualWordPublicCarry
@[expose] public section

/-! Ordered full clause-word calibration. Each original slot displays its
own variable warning, not merely the conjunction of the other two. The
first physical slot supplies all three true bare streams in original order. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter
namespace Response.SATModel.EnergyBridge

abbrev ClauseRootPublic := BareTriple × ((LiteralTriple Bool × (Fin 3→Bool))×ℕ)

def nativeClauseWordStream (w : SignedClauseWorld×ℕ) : NativeVariableWordStream :=
  fun d=>actualClauseNamedRead d w

def genuineClauseRootPublic (w : SignedClauseWorld×ℕ) : ClauseRootPublic :=
  (w.1.1.1,(((rootWarning w.1.1.2.1,rootWarning w.1.1.2.2.1,
    rootWarning w.1.1.2.2.2),w.1.2),w.2))

def clauseFullBareRecovered (g : BareShapeStream→WholeHalf) (w : NativeVariableWordStream) :
    BareTriple :=
  let b := fun d=>(fullWordAt d w 0).2.1 (Fin.last d)
  (g (fun d=>(b d).1),g (fun d=>(b d).2.1),g (fun d=>(b d).2.2))

def clauseFullLocalWarnings (w : NativeVariableWordStream) : LiteralTriple Bool :=
  ((fullWordAt 0 w 0).2.2.1,(fullWordAt 0 w 1).2.2.1,(fullWordAt 0 w 2).2.2.1)

def nativeClauseWordToPublic (g : BareShapeStream→WholeHalf) (w : NativeVariableWordStream) :
    ClauseRootPublic :=
  (clauseFullBareRecovered g w,((clauseFullLocalWarnings w,fun i=>(fullWordAt 0 w i.val).1),
    (w 0).2.val))

theorem clauseWordStream_fst (d : ℕ) (w : SignedClauseWorld×ℕ) (h : w.2<3) :
    (nativeClauseWordStream w d).1=actualClauseSignedWord d w.1 := by
  change (readNamedPhysicalPort (actualClauseSignedWord d) (defaultWordPort (defaultSignedEdge d)) w).1=_
  rw [readNamedPhysicalPort,dite_eq_left (show w.2<(actualClauseSignedWord d w.1).1 from h)]

theorem clauseWordStream_entry (w : SignedClauseWorld×ℕ) (h : w.2<3) :
    (nativeClauseWordStream w 0).2.val=w.2 := by
  change (readNamedPhysicalPort (actualClauseSignedWord 0) (defaultWordPort (defaultSignedEdge 0)) w).2.val=_
  rw [readNamedPhysicalPort,dite_eq_left (show w.2<(actualClauseSignedWord 0 w.1).1 from h)]

theorem clauseWordStream_slot (d : ℕ) (w : SignedClauseWorld×ℕ) (h : w.2<3) (i : Fin 3) :
    fullWordAt d (nativeClauseWordStream w) i.val=
      signedActualEdgeReport d (literalClauseFront i w.1.1,w.1.2 i) := by
  unfold fullWordAt
  rw [clauseWordStream_fst d w h,dite_eq_left (show i.val<(actualClauseSignedWord d w.1).1 from i.isLt)]
  rfl

theorem clauseWordStream_own_bit (w : SignedClauseWorld×ℕ) (h : w.2<3) (i : Fin 3) :
    (fullWordAt 0 (nativeClauseWordStream w) i.val).2.2.1=
      (literalFront i (rootWarning w.1.1.2.1,rootWarning w.1.1.2.2.1,
        rootWarning w.1.1.2.2.2)).1 := by
  rw [clauseWordStream_slot 0 w h i]
  by_cases h0 : i.val=0
  · simp [signedActualEdgeReport,literalEdgeReport,literalEdgeBits,literalClauseFront,literalFront,h0]
  · by_cases h1 : i.val=1 <;>
      simp [signedActualEdgeReport,literalEdgeReport,literalEdgeBits,literalClauseFront,literalFront,h0,h1]

theorem nativeClauseWordToPublic_actual (g : BareShapeStream→WholeHalf)
    (w : SignedClauseWorld×ℕ) (h : w.2<3)
    (hG₀ : g (literalBareStream w.1.1.1.1)=w.1.1.1.1)
    (hG₁ : g (literalBareStream w.1.1.1.2.1)=w.1.1.1.2.1)
    (hG₂ : g (literalBareStream w.1.1.1.2.2)=w.1.1.1.2.2) :
    nativeClauseWordToPublic g (nativeClauseWordStream w)=genuineClauseRootPublic w := by
  unfold nativeClauseWordToPublic genuineClauseRootPublic
  apply Prod.ext
  · have hs (d : ℕ) : (fullWordAt d (nativeClauseWordStream w) 0).2.1 (Fin.last d)=
        (literalBareStream w.1.1.1.1 d,literalBareStream w.1.1.1.2.1 d,
          literalBareStream w.1.1.1.2.2 d) := by
      rw [show 0 = (0 : Fin 3).val from rfl,clauseWordStream_slot d w h]
      rfl
    unfold clauseFullBareRecovered
    simp_rw [hs]
    exact Prod.ext hG₀ (Prod.ext hG₁ hG₂)
  · refine Prod.ext (Prod.ext ?_ ?_) (clauseWordStream_entry w h)
    · have hb (i : Fin 3) := clauseWordStream_own_bit w h i
      exact Prod.ext (hb 0) (Prod.ext (hb 1) (hb 2))
    · funext i
      change (fullWordAt 0 (nativeClauseWordStream w) i.val).1 = w.1.2 i
      rw [clauseWordStream_slot 0 w h i]
      rfl

def clauseWordFromPublic (d : ℕ) (p : ClauseRootPublic) : CountedReport (SignedLiteralEdgeReport d) :=
  ⟨3,fun i =>
    let b := literalFront i p.1
    let u := literalFront i p.2.1.1
    (p.2.1.2 i,(fun k=>(literalBareStream b.1 k.val,literalBareStream b.2.1 k.val,
      literalBareStream b.2.2 k.val)),(u.1,u.2.1 && u.2.2))⟩

theorem clauseWordFromPublic_actual (d : ℕ) (w : SignedClauseWorld×ℕ) :
    clauseWordFromPublic d (genuineClauseRootPublic w)=actualClauseSignedWord d w.1 := by
  refine countedReport_eq_from_cast rfl ?_
  intro i
  refine Prod.ext rfl ?_
  refine Prod.ext rfl ?_
  change (let u := literalFront i (rootWarning w.1.1.2.1,rootWarning w.1.1.2.2.1,
    rootWarning w.1.1.2.2.2); (u.1,u.2.1 && u.2.2)) =
      literalEdgeBits (literalClauseFront i w.1.1)
  by_cases h0 : i.val=0
  · simp [literalFront,literalEdgeBits,literalClauseFront,h0]
  · by_cases h1 : i.val=1 <;> simp [literalFront,literalEdgeBits,literalClauseFront,h0,h1]

def publicToNativeClauseWord (w : ClauseRootPublic) : NativeVariableWordStream :=
  fun d=>readNamedPhysicalPort (clauseWordFromPublic d) (defaultWordPort (defaultSignedEdge d)) (w,w.2.2)

theorem publicToNativeClauseWord_actual (w : SignedClauseWorld×ℕ) :
    publicToNativeClauseWord (genuineClauseRootPublic w)=nativeClauseWordStream w := by
  funext d
  change (if h : w.2<(clauseWordFromPublic d (genuineClauseRootPublic w)).1 then
    ⟨clauseWordFromPublic d (genuineClauseRootPublic w),⟨w.2,h⟩⟩ else defaultWordPort (defaultSignedEdge d)) =
    (if h : w.2<(actualClauseSignedWord d w.1).1 then
    ⟨actualClauseSignedWord d w.1,⟨w.2,h⟩⟩ else defaultWordPort (defaultSignedEdge d))
  rw [clauseWordFromPublic_actual]

#print axioms nativeClauseWordToPublic_actual
#print axioms publicToNativeClauseWord_actual
end Response.SATModel.EnergyBridge
