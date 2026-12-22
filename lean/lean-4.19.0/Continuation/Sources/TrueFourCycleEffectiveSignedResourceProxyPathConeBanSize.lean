module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeConeReadout
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open scoped BigOperators Classical
noncomputable section

/-- At the canonical native configuration, the disabled nonseed
catalogue is a subset of the L distinct named faces. Count the
original seed separately. This is not a claim that long cones have
polylogarithmically many banned faces. -/
theorem effective_proxy_cone_total_ban_size
    {Root : Type*} {g : Graph} {os : List Offer}
    {B q N row L v : ℕ} {xs : Fin (L+1)↪ℕ} {ban : Finset Offer} {κ : ℝ}
    (y : NativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q) (n:=N)
      (row:=row) (v:=v) (xs:=xs) (ban:=ban) (κ:=κ))
    (hSub : ban⊆os.toFinset) (seed : Offer) :
    ((({seed}:Finset Offer)∪ban).card:ℝ)≤(L:ℝ)+1 := by
  let F := (univ : Finset (Fin L)).image (fun i=>(y.tau i).val)
  have hB : ban⊆F := by
    intro U hU
    obtain ⟨j,hj⟩:=(y.ban_iff_named U (List.mem_toFinset.mp (hSub hU))).mp hU
    exact mem_image.mpr ⟨j,mem_univ _,hj⟩
  have hC : ban.card≤L := (Finset.card_le_card hB).trans
    (by simpa [F] using (Finset.card_image_le (s:=(univ:Finset (Fin L))) (f:=fun i=>(y.tau i).val)))
  have hU : (({seed}:Finset Offer)∪ban).card≤1+ban.card := by
    simpa only [Finset.card_singleton] using Finset.card_union_le ({seed}:Finset Offer) ban
  exact_mod_cast (hU.trans (show 1+ban.card≤L+1 by omega))

#print axioms effective_proxy_cone_total_ban_size
end
end JSP960.TrueFourCycle
