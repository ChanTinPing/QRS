module

-- Source-only: literal virtual-close to real tape, before analytic port calibration.
public import TrueFourCycleOpenWedgePortRelativeRebase
public import TrueFourCycleOpenWedgeCanonicalConfig
public import TrueFourCycleOpenWedgeCfgCompare
public import TrueFourCycleEffectiveRelativeCoreLifeTail
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter MeasureTheory Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.FirstMoment JSP960.BookSingleSurvival.PrefixMixture
open scoped Classical Topology BigOperators
noncomputable section

theorem adjacent_open_cone_live_ban_card
    {Root : Type*} {g : Graph} {os : List Offer}
    {B q n row L v : ℕ} {xs : Fin (L+1)↪ℕ} {ban : Finset Offer} {κ : ℝ}
    (y : OpenWedgeNativeConeCfg (Root:=Root) (g:=g) (os:=os) (B:=B) (q:=q) (n:=n)
      (row:=row) (v:=v) (xs:=xs) (ban:=ban) (κ:=κ))
    (hSub : ban⊆os.toFinset) : ban.card≤L := by
  let R := (univ : Finset (Fin L)).image (fun i=>(y.tau i).val)
  have hB : ban⊆R := by
    intro U hU
    obtain ⟨j,hj⟩ := (OpenWedgeNativeConeCfg.ban_iff_named y U
      (List.mem_toFinset.mp (hSub hU))).mp hU
    exact mem_image.mpr ⟨j,mem_univ _,hj⟩
  exact (Finset.card_le_card hB).trans (by
    simpa only [R,card_univ,Fintype.card_fin] using
      (Finset.card_image_le (s:=(univ : Finset (Fin L))) (f:=fun i=>(y.tau i).val)))

theorem adjacent_open_real_lifetime_eq_real_tape
    {g : Graph} (all : Finset Offer) (T : Offer) (f : Edge)
    (hf : f∉g.toFinset) (hT : f∈faceEdges T)
    (inc : g.toFinset⊆(f::g).toFinset) (B d : ℕ) (ban : Finset Offer)
    (e : HostEdge g) (t : ℝ) (ht : t<2) :
    offLifetimeTail (nativeEffectivePortLifeLaw (os:=seedDisabledCatalog all g T) (B:=B)
      ban d (closureHostEdge inc e)) t =
    offLifetimeTail (nativeEffectivePortLifeLaw (os:=suffixCatalog all g) (B:=B)
      ban d e) t := by
  have hReal : ∀ U : OfferType (trimOffers (suffixCatalog all g) ban),
      ∀ a∈U.val.edges,a∈g.toFinset := by
    intro U a ha
    have hU := (mem_trim_iff (suffixCatalog all g) ban U.val).mp (List.mem_toFinset.mp U.property)
    exact List.mem_toFinset.mpr ((eligible_iff_edges.mp (suffixCatalog_eligible all g _ (List.mem_toFinset.mpr hU.1))) a ha)
  rw [open_wedge_seed_absent_from_real_suffix all g T f hf hT]
  rw [open_wedge_strict_real_port_tail_rebase (B:=B) inc ban hReal e d ht]
  exact (effective_core_native_port_life_tail_exact ban d e ht).symm

#print axioms adjacent_open_real_lifetime_eq_real_tape
end
end JSP960.TrueFourCycle
