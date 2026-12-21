module

public import ERResidualAgreement
public import ERReportWholeOldFreshSplit
public import ERReportActualD2
@[expose] public section

/-! The fresh port word on the deleted star recovers the original letters at every physical address. -/
noncomputable section
namespace Response.ERLower.Macro
open Filter Finset Response.ER Response.ER.Profile Response.ER.Probe
open Response.SATGraph hiding Slots
open PortPool ReportFixed MeasureTheory
open scoped Classical Topology BoundedContinuousFunction

variable {A : Type} [Fintype A]
local instance : MeasurableSpace (Channel A) := borel _
local instance : BorelSpace (Channel A) := ⟨rfl⟩
open Response.ER.Pins

open Response.SATGraph.Pairing Response.Observation
variable {l k : ℕ} {d : ℝ}


variable {S J : Type} {t : ℕ} (R : Finset S) (r : S) (hr : r ∈ R)
    (e : Fin t ≃ SiblingSlots R r)
    {root : J} (order : Fin t ≃ OtherPorts root)

def ReadsStar (w : S → A) (v : J → A) :=
  v root = w r ∧ ∀ i, v (order i).val = w (e i).val

omit [Fintype A] in
theorem recover_letters (w : S → A) (v : J → A) (h : ReadsStar R r e order w v) :
    restoreLetters R r hr e order (keptWord R w) v = w := by
  funext s
  obtain ⟨((x|y)|⟨⟩),rfl⟩ := (splitPhysical R r hr).surjective s
  · simp only [restoreLetters,Equiv.symm_apply_apply]
    rfl
  · simp only [restoreLetters,Equiv.symm_apply_apply]
    have hy := h.2 (e.symm y)
    rw [Equiv.apply_symm_apply] at hy
    exact hy
  · simp only [restoreLetters,Equiv.symm_apply_apply]
    exact h.1

private theorem sibling_val {a b : S} (p : a = b)
    (s : SiblingSlots R a) :
    (Equiv.cast (congrArg (SiblingSlots R) p) s).val = s.val := by cases p; rfl

variable {j : ℕ} (s : Slots (j*B l)) (z : Z l)

def physicalFresh (w : Slots (j*B l) → A) (p : Fin (z.val+1)) :=
  w (physicalStarPort (nominalMacroAddress s) z (nominalStarAddress s z) p)

omit [Fintype A] in
theorem reads_nominal (w : Slots (j*B l) → A) :
    ReadsStar (trueNominalStar s z) s (trueNominalSiblings s z)
      (nominalFreshCoordinates s z) w (physicalFresh s z w) := by
  constructor
  · exact congrArg w (nominal_physical_port s z)
  · intro i
    apply congrArg w
    unfold trueNominalSiblings
    dsimp only [Equiv.trans_apply]
    exact (sibling_val (trueNominalStar s z) (nominal_physical_port s z)
      (actualStarSiblings (nominalMacroAddress s) z (nominalStarAddress s z)
        (nominalPortAddress s z) (nominalFreshCoordinates s z i))).symm

#print axioms reads_nominal
#print axioms recover_letters
end Response.ERLower.Macro
