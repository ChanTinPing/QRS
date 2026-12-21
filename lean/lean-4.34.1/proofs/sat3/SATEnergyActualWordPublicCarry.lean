module

public import SATEnergyActualWordRecoverPublic
@[expose] public section

/-! Opposite direction of complete-word public calibration. Every visible
outgoing symbol is a deterministic function of the one full genuine bare
star and its ordered clause-hit vector, plus the physical selected ordinal.
The two hidden child hits producing one clause conjunction are not exposed. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Filter Response.SATModel.CensusReturn
namespace Response.SATModel.EnergyBridge

abbrev VariableRootPublic := WholeStar × ((Bool→ℕ→Bool) × ℕ)

def genuineVariableRootPublic (w : RootVariableWorld×ℕ) : VariableRootPublic :=
  (w.1.1,(nativeLocalHit w.1,w.2))

def publicVariableArmSafe (p : WholeStar) (b : Bool→ℕ→Bool) (s : Bool)
    (skip : Option ℕ) : Prop :=
  ∀ j : ℕ,j < (originalSignArm p s).1 → some j ≠ skip → b s j=false

def variablePortFromLocalPublic (d : ℕ) (s : Bool) (j : ℕ)
    (p : WholeStar) (b : Bool→ℕ→Bool) : SignedLiteralEdgeReport d :=
  (s,(fun k =>
      let x:=variablePortBare s j p
      (literalBareStream x.1 k.val,literalBareStream x.2.1 k.val,literalBareStream x.2.2 k.val)),
    (decide (¬ publicVariableArmSafe p b (!s) none ∧ publicVariableArmSafe p b s (some j)),b s j))

theorem publicVariableArmSafe_actual (w : RootVariableWorld) (s : Bool) (skip : Option ℕ) :
    publicVariableArmSafe w.1 (nativeLocalHit w) s skip ↔ previousArmSafe s skip w := by
  constructor
  · intro h i hi hs
    simpa only [nativeLocalHit,ite_eq_left hi] using h i hi hs
  · intro h i hi hs
    simpa only [nativeLocalHit,ite_eq_left hi] using h i hi hs

theorem variablePortFromLocalPublic_actual (d : ℕ) (w : RootVariableWorld) (s : Bool)
    (j : Fin (originalSignArm w.1 s).1) :
    variablePortFromLocalPublic d s j.val w.1 (nativeLocalHit w)=variablePortSymbol d s j.val w := by
  refine Prod.ext rfl ?_
  refine Prod.ext rfl ?_
  change (decide (¬ publicVariableArmSafe w.1 (nativeLocalHit w) (!s) none ∧
      publicVariableArmSafe w.1 (nativeLocalHit w) s (some j.val)),nativeLocalHit w s j.val)=_
  rw [publicVariableArmSafe_actual,publicVariableArmSafe_actual,nativeLocalHit,ite_eq_left j.isLt]
  rfl

def publicVariableArmWord (d : ℕ) (s : Bool) (w : VariableRootPublic) :
    CountedReport (LiteralEdgeReport d) :=
  ⟨(originalSignArm w.1 s).1,fun j=>(variablePortFromLocalPublic d s j.val w.1 w.2.1).2⟩

def publicVariableWord (d : ℕ) (w : VariableRootPublic) :
    CountedReport (SignedLiteralEdgeReport d) :=
  joinSignedWords (publicVariableArmWord d false w) (publicVariableArmWord d true w)

def publicToNativeVariableWordStream (w : VariableRootPublic) : NativeVariableWordStream :=
  fun d=>readNamedPhysicalPort (publicVariableWord d) (defaultWordPort (defaultSignedEdge d)) (w,w.2.2)

theorem publicVariableArmWord_actual (d : ℕ) (s : Bool) (w : RootVariableWorld×ℕ) :
    publicVariableArmWord d s (genuineVariableRootPublic w)=actualVariableArmWord d s w.1 := by
  refine countedReport_eq_from_cast rfl ?_
  intro j
  exact congrArg Prod.snd (variablePortFromLocalPublic_actual d w.1 s j)

theorem publicToNativeVariableWordStream_actual (w : RootVariableWorld×ℕ) :
    publicToNativeVariableWordStream (genuineVariableRootPublic w)=nativeVariableWordStream w := by
  funext d
  have hf : publicVariableWord d (genuineVariableRootPublic w)=actualVariableSignedWord d w.1 := by
    unfold publicVariableWord actualVariableSignedWord
    rw [publicVariableArmWord_actual,publicVariableArmWord_actual]
  change (if h : w.2<(publicVariableWord d (genuineVariableRootPublic w)).1 then
    ⟨publicVariableWord d (genuineVariableRootPublic w),⟨w.2,h⟩⟩ else defaultWordPort (defaultSignedEdge d)) =
    (if h : w.2<(actualVariableSignedWord d w.1).1 then
    ⟨actualVariableSignedWord d w.1,⟨w.2,h⟩⟩ else defaultWordPort (defaultSignedEdge d))
  rw [hf]

def nativeWordStreamToPublic (g : BareShapeStream→WholeHalf) (w : NativeVariableWordStream) :
    VariableRootPublic :=
  (fullWordRecoveredStar g w,(fullWordRecoveredHit w,(w 0).2.val))

theorem nativeWordStreamToPublic_actual {g : BareShapeStream→WholeHalf} (hg : Measurable g)
    (hG : ∀ᵐ p ∂wholeBareLaw,g (literalBareStream p)=p) :
    ∀ᵐ p ∂wholeStarLaw, ∀ (r : MarkedPath) (j : ℕ), j<actualVariableDegree (p,r) →
      nativeWordStreamToPublic g (nativeVariableWordStream ((p,r),j))=
        genuineVariableRootPublic ((p,r),j) := by
  filter_upwards [variableWordStream_recovered_public hg hG] with p hp
  intro r j hj
  obtain ⟨ha,hb,hj'⟩ := hp r j hj
  exact Prod.ext ha (Prod.ext (funext (fun s=>funext (hb s))) hj')

#print axioms publicToNativeVariableWordStream_actual
#print axioms nativeWordStreamToPublic_actual
end Response.SATModel.EnergyBridge
