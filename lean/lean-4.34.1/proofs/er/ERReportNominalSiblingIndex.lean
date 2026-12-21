module

public import ERReportNominalDecode
public import Mathlib.Logic.Equiv.Fin.Basic
@[expose] public section

/-! Canonical residual degree and physical sibling numbering for an
actual physical address and its supported public type. -/
open scoped Classical BigOperators
open Finset Response.ER Response.ER.Probe Response.ER.Pins
open Response.SATGraph hiding Slots
open Response.SATGraph.Pairing Response.ER.Profile Response.ERLower.Macro
noncomputable section
namespace Response.ERLower.ReportFixed

variable {l j : ℕ} (r : Slots (j*B l)) (z : Z l)

def trueNominalStar : Finset (Slots (j*B l)) :=
  actualStarAddresses (nominalMacroAddress r) z (nominalStarAddress r z)

theorem true_nominal_root_mem : r ∈ trueNominalStar r z := by
  have h := actualStarPort_mem (nominalMacroAddress r) z (nominalStarAddress r z) (nominalPortAddress r z)
  change _ ∈ trueNominalStar r z at h
  rwa [nominal_physical_port r z] at h

def nominalFreshCoordinates : Fin z.val ≃ OtherPorts (nominalPortAddress r z) :=
  finSuccAboveEquiv (nominalPortAddress r z)

def trueNominalSiblings : Fin z.val ≃ SiblingSlots (trueNominalStar r z) r := by
  let r₀ := physicalStarPort (nominalMacroAddress r) z (nominalStarAddress r z) (nominalPortAddress r z)
  let Q : SiblingSlots (trueNominalStar r z) r₀ ≃ SiblingSlots (trueNominalStar r z) r :=
    Equiv.cast (congrArg (SiblingSlots (trueNominalStar r z)) (nominal_physical_port r z))
  exact (nominalFreshCoordinates r z).trans
    ((actualStarSiblings (nominalMacroAddress r) z (nominalStarAddress r z) (nominalPortAddress r z)).trans Q)

private theorem sibling_cast_val {S : Type} {R : Finset S} {a b : S} (h : a = b)
    (s : SiblingSlots R a) :
    (Equiv.cast (congrArg (SiblingSlots R) h) s).val = s.val := by cases h; rfl

theorem true_nominal_fresh_tags {A : Type} {k : ℕ}
    (x : Input l A k j) (old : Fin (count z) → Star l A k z) (w : Star l A k z)
    (b : Fin z.val) :
    attachedWord (trueNominalStar r z) r
      (labels (replaceTrueStar (nominalMacroAddress r) z (nominalStarAddress r z) x old w))
      (trueNominalSiblings r z b) = (w (nominalFreshCoordinates r z b).val).tag := by
  change labels (replaceTrueStar (nominalMacroAddress r) z (nominalStarAddress r z) x old w)
    (trueNominalSiblings r z b).val = _
  have same : (trueNominalSiblings r z b).val =
      (actualStarSiblings (nominalMacroAddress r) z (nominalStarAddress r z) (nominalPortAddress r z)
        (nominalFreshCoordinates r z b)).val := by
    unfold trueNominalSiblings
    dsimp only [Equiv.trans_apply]
    exact sibling_cast_val (nominal_physical_port r z) _
  rw [same]
  exact actualStarSiblings_tag (nominalMacroAddress r) z (nominalStarAddress r z) (nominalPortAddress r z)
    (nominalFreshCoordinates r z b) x old w

end Response.ERLower.ReportFixed

#print axioms Response.ERLower.ReportFixed.trueNominalSiblings
#print axioms Response.ERLower.ReportFixed.true_nominal_fresh_tags
