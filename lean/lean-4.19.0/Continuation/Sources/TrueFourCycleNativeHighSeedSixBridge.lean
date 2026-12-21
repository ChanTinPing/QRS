module

public import TrueFourCycleNativeRawSixCapacity
public import TrueFourCycleNativeLateGenuineCanonicalSix
public import TrueFourCycleNativeSeedSignedDiscard
@[expose] public section

/-! Exact identity between the larger logical address capacity used
for clean-cell comparisons and the charged canonical physical six
record. Both have the same actual prefix, raw time tape and depth. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
noncomputable section

set_option maxHeartbeats 10000000 in
theorem native_high_genuine_seed_extra_is_charged_physical_excess
    {n : ℕ} {all : Finset Offer} {g : Graph} {T : Offer} {a eta : ℝ}
    (hG : NativeTerminalEndpoint n a all g) (hT : Eligible g T)
    (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
    (pivot : OfferType (seedDisabledCatalog all g T))
    (hLocal : BannedPrivateUpper g (seedDisabledCatalog all g T) (nativeTerminalDepth n)
      (nativeTerminalDepth n) (lowerCommonD n) eta (2+2*(17*40)))
    (x : RealKeys (seedDisabledCatalog all g T) Bool→ℝ) :
    let os := seedDisabledCatalog all g T
    let hinit := seed_disabled_catalog_eligible all g T
    let q := nativeTerminalDepth n
    let B := 2*q
    let phys : OfferType os≃Fin (Fintype.card (OfferType os)) := Fintype.equivFin _
    let r (j : Fin 3) := nativeSeedScanRoot all B hT (roots j)
    let P := actualPresentation Unit g os B hinit
    (extraSnapshot P (faceEdges T) (faceVerts T) (mixedTrace P q (List.ofFn
      (trueRawSixJob phys pivot r t x)))).card =
      actualSixExcess (nativeSeedSixHost all T hG hT roots t pivot hLocal) (nativeFin2Tape x) := by
  classical
  intro os hinit q B phys r P
  have hB : q≤B := by unfold B; omega
  have h := true_raw_six_extra_ignores_capacity hinit q hB q phys pivot r t x
    (faceEdges T) (faceVerts T)
  rw [←h]
  rw [true_raw_six_jobs_are_canonical hinit]
  have hRoot (j : Fin 3) : lowerCapacityCall q (r j)=nativeSeedScanRoot all q hT (roots j) := by
    simp only [r,nativeSeedScanRoot,nativeTerminalRoot,lower_capacity_root]
  simp only [hRoot]
  simp only [actualSixExcess,nativeSeedSixHost,triangleSeed_same_edges]
  rfl

end
end JSP960.TrueFourCycle
