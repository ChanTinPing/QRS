module

public import SATEnergyActualWordFullBareSupport
public import SATEnergyVariableWordBitsShallow
@[expose] public section

/-! Full public variable star from its genuine complete marked word:
decode each incident clause pair from the two reverse bare streams,
and keep exact negative/positive order, local hit vector and entry. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter Response.SATModel.CensusReturn
namespace Response.SATModel.EnergyBridge

abbrev NativeVariableWordStream := (d : ℕ)→AtWordPort (SignedLiteralEdgeReport d)

def nativeVariableWordStream (w : RootVariableWorld×ℕ) : NativeVariableWordStream :=
  fun d=>actualVariableNamedRead d w

def fullWordAt (d : ℕ) (w : NativeVariableWordStream) (i : ℕ) : SignedLiteralEdgeReport d :=
  if h : i<(w d).1.1 then (w d).1.2 ⟨i,h⟩ else defaultSignedEdge d

def fullWordSignCount (w : NativeVariableWordStream) (s : Bool) : ℕ :=
  signedProfile Prod.fst (w 0).1 s

def fullWordArmIndex (w : NativeVariableWordStream) (s : Bool) (j : ℕ) : ℕ :=
  (if s then fullWordSignCount w false else 0)+j

def fullWordChildArm (g : BareShapeStream→WholeHalf) (w : NativeVariableWordStream) (s : Bool) :
    CountedReport WholeClauseHalf :=
  ⟨fullWordSignCount w s,fun j =>
    let a := fun d=>(fullWordAt d w (fullWordArmIndex w s j.val)).2.1 (Fin.last d)
    (g (fun d=>(a d).2.1),g (fun d=>(a d).2.2))⟩

def fullWordRecoveredStar (g : BareShapeStream→WholeHalf) (w : NativeVariableWordStream) :
    WholeStar :=
  (fullWordChildArm g w true,fullWordChildArm g w false)

def fullWordRecoveredHit (w : NativeVariableWordStream) (s : Bool) (j : ℕ) : Bool :=
  if j<fullWordSignCount w s then
    (fullWordAt 0 w (fullWordArmIndex w s j)).2.2.2 else false

theorem variableWordStream_fst (d : ℕ) (w : RootVariableWorld×ℕ) (h : w.2<actualVariableDegree w.1) :
    (nativeVariableWordStream w d).1=actualVariableSignedWord d w.1 := by
  have h' : w.2<(actualVariableSignedWord d w.1).1 := h
  change (readNamedPhysicalPort (actualVariableSignedWord d) (defaultWordPort (defaultSignedEdge d)) w).1=_
  rw [readNamedPhysicalPort,dite_eq_left h']

theorem variableWordStream_entry (w : RootVariableWorld×ℕ) (h : w.2<actualVariableDegree w.1) :
    (nativeVariableWordStream w 0).2.val=w.2 := by
  have h' : w.2<(actualVariableSignedWord 0 w.1).1 := h
  change (readNamedPhysicalPort (actualVariableSignedWord 0) (defaultWordPort (defaultSignedEdge 0)) w).2.val=_
  rw [readNamedPhysicalPort,dite_eq_left h']

theorem variableWordStream_count (w : RootVariableWorld×ℕ) (h : w.2<actualVariableDegree w.1)
    (s : Bool) : fullWordSignCount (nativeVariableWordStream w) s=(originalSignArm w.1.1 s).1 := by
  unfold fullWordSignCount
  rw [variableWordStream_fst 0 w h,actualVariableSignedWord,signedProfile_join]
  cases s <;> rfl

theorem variableWordStream_slot (d : ℕ) (w : RootVariableWorld×ℕ) (h : w.2<actualVariableDegree w.1)
    (s : Bool) (j : Fin (originalSignArm w.1.1 s).1) :
    fullWordAt d (nativeVariableWordStream w) (fullWordArmIndex (nativeVariableWordStream w) s j.val) =
      variablePortSymbol d s j.val w.1 := by
  unfold fullWordAt fullWordArmIndex
  rw [variableWordStream_count w h false,variableWordStream_fst d w h]
  let n := (originalSignArm w.1.1 false).1
  let m := (originalSignArm w.1.1 true).1
  cases s
  · have hI : j.val<n+m := by
      have ht : j.val<n := j.isLt
      omega
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    change (if hh : j.val<(actualVariableSignedWord d w.1).1 then
      (actualVariableSignedWord d w.1).2 ⟨j.val,hh⟩ else defaultSignedEdge d)=_
    rw [dite_eq_left (show j.val<(actualVariableSignedWord d w.1).1 from hI)]
    change (Fin.addCases (motive:=fun _=>SignedLiteralEdgeReport d) (fun i : Fin n => (false,(variablePortSymbol d false i.val w.1).2))
      (fun i : Fin m => (true,(variablePortSymbol d true i.val w.1).2)) (Fin.castAdd m j))=_
    rw [Fin.addCases_left]
    rfl
  · have hI : n+j.val<n+m := by
      have ht : j.val<m := j.isLt
      omega
    change (if hh : n+j.val<(actualVariableSignedWord d w.1).1 then
      (actualVariableSignedWord d w.1).2 ⟨n+j.val,hh⟩ else defaultSignedEdge d)=_
    rw [dite_eq_left (show n+j.val<(actualVariableSignedWord d w.1).1 from hI)]
    change (Fin.addCases (motive:=fun _=>SignedLiteralEdgeReport d) (fun i : Fin n => (false,(variablePortSymbol d false i.val w.1).2))
      (fun i : Fin m => (true,(variablePortSymbol d true i.val w.1).2)) (Fin.natAdd n j))=_
    rw [Fin.addCases_right]
    rfl

theorem variableWordStream_hit (w : RootVariableWorld×ℕ) (h : w.2<actualVariableDegree w.1)
    (s : Bool) (j : ℕ) :
    fullWordRecoveredHit (nativeVariableWordStream w) s j=nativeLocalHit w.1 s j := by
  unfold fullWordRecoveredHit nativeLocalHit
  rw [variableWordStream_count w h s]
  by_cases hj : j<(originalSignArm w.1.1 s).1
  · rw [ite_eq_left hj,ite_eq_left hj]
    have hh := congrArg (fun z : SignedLiteralEdgeReport 0=>z.2.2.2)
      (variableWordStream_slot 0 w h s ⟨j,hj⟩)
    exact hh
  · rw [ite_eq_right hj,ite_eq_right hj]

theorem countedReport_eq_from_cast {X : Type} {u v : CountedReport X} (h : u.1=v.1)
    (hh : ∀ j : Fin u.1,u.2 j=v.2 (Fin.cast h j)) : u=v := by
  rcases u with ⟨n,x⟩
  rcases v with ⟨m,y⟩
  change n=m at h
  subst m
  congr 1
  funext j
  exact hh j

theorem variableWordStream_child_arm (g : BareShapeStream→WholeHalf)
    (w : RootVariableWorld×ℕ) (h : w.2<actualVariableDegree w.1) (s : Bool)
    (hG : ∀ j : Fin (originalSignArm w.1.1 s).1,
      g (literalBareStream ((originalSignArm w.1.1 s).2 j).1)=((originalSignArm w.1.1 s).2 j).1 ∧
      g (literalBareStream ((originalSignArm w.1.1 s).2 j).2)=((originalSignArm w.1.1 s).2 j).2) :
    fullWordChildArm g (nativeVariableWordStream w) s=originalSignArm w.1.1 s := by
  have hL := variableWordStream_count w h s
  apply countedReport_eq_from_cast hL
  intro i
  let j : Fin (originalSignArm w.1.1 s).1 := Fin.cast hL i
  have hI : j.val < (originalSignArm w.1.1 s).1 := j.isLt
  have hPart : rawClauseAt j.val (originalSignArm w.1.1 s)=(originalSignArm w.1.1 s).2 j := by
    simp [rawClauseAt,pickCounted,hI]
  have hShape (d : ℕ) : (fullWordAt d (nativeVariableWordStream w)
      (fullWordArmIndex (nativeVariableWordStream w) s i.val)).2.1 (Fin.last d) =
      (literalBareStream (variablePortBare s j.val w.1.1).1 d,
       literalBareStream ((originalSignArm w.1.1 s).2 j).1 d,
       literalBareStream ((originalSignArm w.1.1 s).2 j).2 d) := by
    have hJ : i.val=j.val := rfl
    rw [hJ,variableWordStream_slot d w h s j]
    change (literalBareStream (variablePortBare s j.val w.1.1).1 d,
      literalBareStream (rawClauseAt j.val (originalSignArm w.1.1 s)).1 d,
      literalBareStream (rawClauseAt j.val (originalSignArm w.1.1 s)).2 d) = _
    rw [hPart]
  change (g (fun d=>(fullWordAt d (nativeVariableWordStream w)
      (fullWordArmIndex (nativeVariableWordStream w) s i.val)).2.1 (Fin.last d) |>.2.1),
    g (fun d=>(fullWordAt d (nativeVariableWordStream w)
      (fullWordArmIndex (nativeVariableWordStream w) s i.val)).2.1 (Fin.last d) |>.2.2)) = _
  simp_rw [hShape]
  exact Prod.ext (hG j).1 (hG j).2

theorem variableWordStream_recovered_public {g : BareShapeStream→WholeHalf} (hg : Measurable g)
    (hG : ∀ᵐ p ∂wholeBareLaw,g (literalBareStream p)=p) :
    ∀ᵐ p ∂wholeStarLaw, ∀ (r : MarkedPath) (j : ℕ), j<actualVariableDegree (p,r) →
      fullWordRecoveredStar g (nativeVariableWordStream ((p,r),j))=p ∧
      (∀ (s : Bool) (i : ℕ),fullWordRecoveredHit (nativeVariableWordStream ((p,r),j)) s i=
        nativeLocalHit (p,r) s i) ∧
      (nativeVariableWordStream ((p,r),j) 0).2.val=j := by
  filter_upwards [actualWholeStar_children_decodable hg hG] with p hp
  intro r j hj
  exact ⟨Prod.ext (variableWordStream_child_arm g ((p,r),j) hj true (hp true))
    (variableWordStream_child_arm g ((p,r),j) hj false (hp false)),
    variableWordStream_hit ((p,r),j) hj,variableWordStream_entry ((p,r),j) hj⟩

#print axioms variableWordStream_slot
#print axioms variableWordStream_recovered_public
end Response.SATModel.EnergyBridge
