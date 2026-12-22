module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeOwnedIntegral
public import TrueFourCycleOpenWedgePhysicalOwnerSum
public import TrueFourCycleNativeLateLongExteriorCanonicalHost
@[expose] public section

/-! A valid oriented owner is literally the matching isolated-closure
configuration on the same tape: seed, trimmed list, root order,
horizons and enrollment test. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem native_open_wedge_owner_eq_cfg_score
    {Root : Type*} {g : Graph} {os : List Offer} {B q n row L m v : ℕ}
    {xs : Fin (L+1)↪ℕ} {κ : ℝ}
    (y : OpenWedgeNativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q)
      (n:=n) (row:=row) (v:=v) (xs:=xs) (ban:=nativeLongConeBan os (conePathCore v xs)) (κ:=κ))
    (T : Offer) (first fake : Edge)
    (hV : (OpenWedgeChartCore.mk L xs).valid T g v first fake)
    (phys : OfferType os≃Fin m) (p : OfferType os) (x : RealKeys os Bool→ℝ) :
    nativeOpenWedgeCellRawScore y.init T v first fake ⟨L,xs⟩ phys p q y.r y.t x =
      nativePhysicalConeOwned_open_wedge y phys p x := by
  classical
  have hS : within ((OpenWedgeChartCore.mk L xs).support v) g.toFinset=
      conePathCore v xs := hV.2.2.2.2.1
  have hT : faceVerts T=nativeConeOriginalSeen_open_wedge v xs := hV.2.2.1
  unfold nativeOpenWedgeCellRawScore
  rw [ite_eq_left hV,hS,hT]
  unfold originalOwnedRawCore nativePhysicalConeOwned_open_wedge
  rfl

end
end JSP960.TrueFourCycle
