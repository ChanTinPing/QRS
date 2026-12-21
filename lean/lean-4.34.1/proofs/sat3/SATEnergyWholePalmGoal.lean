module

public import SATEnergyCavityPorts
public import SATEnergyEntropyPair
@[expose] public section

/-! The phase before entropy is evaluated: one socket seen at a variable or
at a clause has the Palm edge law, with the full (untruncated) local
prior. The second statement records independence before observing bits. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Response.SATGraph
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge

abbrev Flag := Bool × BareTriple × Bool × Bool

def flag (z : LiteralEdgeWorld × Bool) : Flag := (z.2,z.1.1,literalEdgeBits z.1)
def edgeFlags : Measure Flag :=
  ((rootedClauseWarningLaw.prod (probeMeasure fairBitLaw))).map flag

def vFlag (s : Bool) (j : ℕ) (w : RootVariableWorld) : Flag :=
  (s,variablePortBare s j w.1,variablePortBits s j w)

def cFlag (i : Fin 3) (w : LiteralEdgeWorld × (Fin 3 → Bool)) : Flag :=
  flag (literalClauseFront i w.1,w.2 i)

def intensity := ENNReal.ofReal (3 * Boundary.density)
def WholePalm : Prop :=
  ∀ f : Flag → ℝ≥0∞, Measurable f →
   (∫⁻ w, (∑ j : Fin (originalSignArm w.1 false).1, f (vFlag false j.val w)) +
      (∑ j : Fin (originalSignArm w.1 true).1, f (vFlag true j.val w))
      ∂rootedVariableMarkedLaw) = intensity * ∫⁻ z, f z ∂edgeFlags ∧
   ENNReal.ofReal Boundary.density *
     (∫⁻ w, ∑ i, f (cFlag i w) ∂actualClauseSignedWordBase) =
     intensity * ∫⁻ z, f z ∂edgeFlags

abbrev VLabel (d : ℕ) := Bool × ((i : Fin (d+1)) → BareShape i.val)
abbrev CLabel (d : ℕ) := (i : Fin (d+1)) → BareShape i.val × BareShape i.val
abbrev Tag (d : ℕ) (s : Bool) := if s then CLabel d else VLabel d

def tag {d : ℕ} : (s : Bool) → SignedLiteralEdgeReport d → Tag d s
  | false,j => (j.1,fun i => (j.2.1 i).1)
  | true,j => fun i => (j.2.1 i).2

def tagMass {d : ℕ} (s : Bool) (ℓ : Tag d s) :=
  signedActualEdgeLaw d {j | tag s j = ℓ}

def FreshTags : Prop :=
  ∀ (d : ℕ) (s : Bool) (t : PublicType) (a : Fin t.1 → Tag d (!s)),
    (∑' w : Fin t.1 → SignedLiteralEdgeReport d, if (fun i => tag (!s) (w i)) = a then wordRate d s t w else 0) =
      typeRate d s t * ∏ i, tagMass (d:=d) (!s) (a i)

def SocketBalance := WholePalm ∧ FreshTags
#print axioms physical_four_entropy
end Response.SATModel.ReverseReport.Cavity
