module

public import TrueFourCycleNativeConeComparisonOrder
@[expose] public section

/-! At an actual oriented open-cone cell the true original owned
integral is compared with the explicit heterogeneous effective
path. The two costs are the same scoped exterior and short/long
tail costs already bounded over their anchored rosters. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {g : Graph} {os : List Offer} {B q n row L v m dOrd : ℕ}
variable {xs : Fin (L+1)↪ℕ} {κ : ℝ}

set_option maxHeartbeats 21000000 in
theorem actual_original_cone_cell_to_config_effective
    (T : Offer) (root : Fin 3→Edge)
    (y : NativeConeCfg (Root:=Unit) (g:=g) (os:=os) (B:=B) (q:=q) (n:=n)
      (row:=row) (v:=v) (xs:=xs) (ban:=nativeLongConeBan os (conePathCore v xs)) (κ:=κ))
    (hValid : (OwnedMarkedCore.cone v L xs).valid T g (root 0))
    (hMax : L≤2*q) (hB : 0<B) (hq : q≤B)
    (r : Fin 3→Call Unit g os B) (t : Fin 3→ℝ)
    (hRT : y.r=r∘nativeConeComparisonOrder root v xs)
    (hTT : y.t=t∘nativeConeComparisonOrder root v xs)
    (ht : ∀ i,t i≤1)
    (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    (hFoc : ∀ j,coversFocus (faceVerts T) (physicalCall (r j)).focus)
    (phys : OfferType os≃Fin m)
    (ord : EffectiveScopedBase g os B (nativeLongConeBan os (conePathCore v xs))≃Fin dOrd) :
    let ban := nativeLongConeBan os (conePathCore v xs)
    let W : Measure (ScopeKeys g os B ban Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let ν : Measure (RealKeys os Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    |(1/2:ℝ)*(∑ p : OfferType os,∫ x,nativeOwnedCellRawScore y.init T (root 0)
      (.cone v L xs) phys p q r t x ∂ν)-y.effectiveScore|≤
      (1/2:ℝ)*(∑ u : EffectiveScopedBase g os B ban,
        (W (effectiveCoreExteriorEvent y.init (conePathCore v xs) (conePathVertices v xs)
          ban phys ord q y.r y.t u)).toReal)+nativeConeCellCost q row L := by
  classical
  intro ban W ν
  have hL := hValid.1
  have hV := hValid.2.1
  have hSeed : faceVerts T=nativeConeOriginalSeen v xs := hValid.2.2.1
  have hInd : within (conePathVertices v xs) g.toFinset=conePathCore v xs := y.induced
  have hCompare := actual_owned_cone_integral_error_two_costs y hV hL hMax hB hq
    (fun j=>hTT ▸ ht _) phys ord
  have hCell (p : OfferType os) (x : RealKeys os Bool→ℝ) :
      nativeOwnedCellRawScore y.init T (root 0) (.cone v L xs) phys p q r t x=
        nativePhysicalConeOwned y phys p x := by
    rw [native_owned_cell_compare_order_invariant y.init T (root 0) (.cone v L xs) phys p q r t x
      hHost y.canonical hFoc root v xs,←hRT,←hTT]
    unfold nativeOwnedCellRawScore
    dsimp only
    rw [ite_eq_left hValid]
    simp only [OwnedMarkedCore.support]
    let seed₀ := within (conePathVertices v xs) g.toFinset
    let seed₁ := conePathCore v xs
    let ban₀ := os.toFinset.filter (fun U=>faceEdges U⊆seed₀)
    let ban₁ := nativeLongConeBan os seed₁
    let score (F : Finset Edge) (Z : Finset Offer) (R : Finset ℕ) :=
      originalOwnedRawCore y.init F (conePathVertices v xs) Z phys p q y.r y.t
        (fun z=>conePathVertices v xs⊆advance (actualPresentation Unit g os B y.init) R z) x
    have hBan : ban₀=ban₁ := by
      ext U
      simp only [ban₀,ban₁,nativeLongConeBan,Finset.mem_filter,seed₀,seed₁,hInd]
    change score seed₀ ban₀ (faceVerts T)=score seed₁ ban₁ (nativeConeOriginalSeen v xs)
    calc
      _ = score seed₁ ban₀ (faceVerts T) :=
        congrArg (fun F=>score F ban₀ (faceVerts T)) hInd
      _ = score seed₁ ban₁ (faceVerts T) :=
        congrArg (fun Z=>score seed₁ Z (faceVerts T)) hBan
      _ = _ := congrArg (fun R=>score seed₁ ban₁ R) hSeed
  simp_rw [hCell]
  exact hCompare

end
end JSP960.TrueFourCycle
