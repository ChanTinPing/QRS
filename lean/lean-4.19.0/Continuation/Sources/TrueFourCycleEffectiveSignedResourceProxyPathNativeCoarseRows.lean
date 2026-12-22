module

public import TrueFourCycleNativeCorePortCoarseTail
public import TrueFourCycleNativeOpenCoreIncidences
public import TrueFourCycleNativeConeCfgCompare
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open scoped Classical Topology
noncomputable section

/-- The seed-disabled list has at most two removed named faces per
physical row. No whole-cone cardinality or shortening is needed. -/
theorem effective_proxy_native_cone_local_ban_rows
    {Root : Type*} {g : Graph} {os : List Offer} {B q n row L v : ℕ}
    {xs : Fin (L+1)↪ℕ} {κ : ℝ}
    (y : NativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q) (n:=n)
      (row:=row) (v:=v) (xs:=xs) (ban:=nativeLongConeBan os (conePathCore v xs)) (κ:=κ))
    (hV : ∀ i,v≠xs i) (e : Edge) :
    (incidence (os.toFinset\(trimOffers os (nativeLongConeBan os (conePathCore v xs))).toFinset) e).card≤2 := by
  classical
  let ban := nativeLongConeBan os (conePathCore v xs)
  have hB : os.toFinset\(trimOffers os ban).toFinset⊆namedOldCoreTypes (conePathCore v xs) os.toFinset := by
    intro U hU
    obtain ⟨h₀,h₁⟩ := mem_sdiff.mp hU
    have hIn : U∈ban := by
      by_contra hOut
      exact h₁ (List.mem_toFinset.mpr ((mem_trim_iff _ _ _).mpr
        ⟨List.mem_toFinset.mp h₀,hOut⟩))
    simpa only [ban,nativeLongConeBan,namedOldCoreTypes] using hIn
  have hI : incidence (os.toFinset\(trimOffers os ban).toFinset) e⊆
      incidence (namedOldCoreTypes (conePathCore v xs) os.toFinset) e := by
    intro U hU
    obtain ⟨h₀,h₁⟩ := mem_filter.mp hU
    exact mem_filter.mpr ⟨hB h₀,h₁⟩
  refine (Finset.card_le_card hI).trans (open_cone_named_rows_card_le_two v xs hV
    (fun j=>(y.tau j).val) y.tauVerts _ _ ?_ e)
  intro U hU hUS
  exact y.namesExhaust U (List.mem_toFinset.mp hU) hUS

#print axioms effective_proxy_native_cone_local_ban_rows
end
end JSP960.TrueFourCycle
