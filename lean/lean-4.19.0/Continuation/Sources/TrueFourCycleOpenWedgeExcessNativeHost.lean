module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeExcessHost
public import TrueFourCycleSeedDisabledCalibration
public import TrueFourCycleNativeSeedSixHost
@[expose] public section

/-! Literal accepted-prefix host for the virtual open-wedge excess
proof. The live sorted triangle list remains the seed-disabled list
of the original, unaugmented graph. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Filter
open scoped Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem fake_cons_real_subset (g : Graph) (fake : Edge) :
    g.toFinset⊆(fake::g).toFinset := by
  rw [List.toFinset_cons]
  exact Finset.subset_insert _ _

theorem eligible_fake_cons_of_real (g : Graph) (fake : Edge) (U : Offer)
    (h : Eligible g U) : Eligible (fake::g) U := by
  rw [eligible_iff_edges]
  intro e he
  exact List.mem_toFinset.mp ((fake_cons_real_subset g fake)
    (List.mem_toFinset.mpr (eligible_iff_edges.mp h e he)))

def openWedgeSeedEdge {G : Graph} {T : Offer} (hT : Eligible G T)
    (e : {e // e∈faceEdges T}) : HostEdge G :=
  ⟨e.val,List.mem_toFinset.mpr (eligible_iff_edges.mp hT _ (mem_faceEdges.mp e.property))⟩

def openWedgeSeedRoot {G : Graph} {T : Offer} {os : List Offer} (B : ℕ) (hT : Eligible G T)
    (e : {e // e∈faceEdges T}) : Call Unit G os B :=
  rootCall () {openWedgeSeedEdge hT e}

theorem open_wedge_seed_root_focus {G : Graph} {T : Offer} {os : List Offer} (B : ℕ)
    (hT : Eligible G T) (e : {e // e∈faceEdges T}) :
    (physicalCall (openWedgeSeedRoot (os:=os) B hT e)).focus={e.val} := by
  simp [openWedgeSeedRoot,openWedgeSeedEdge,rootCall,physicalCall,physicalFocus]

theorem open_wedge_seed_root_covers {G : Graph} {T : Offer} {os : List Offer} (B : ℕ)
    (hT : Eligible G T) (e : {e // e∈faceEdges T}) :
    coversFocus (extraSupport (faceEdges T)) (physicalCall (openWedgeSeedRoot (os:=os) B hT e)).focus := by
  rw [open_wedge_seed_root_focus,triangleSeed_same_edges]
  intro f hf
  rw [Finset.mem_singleton.mp hf]
  exact face_edge_endpoints e.property

def nativeOpenWedgeSixHost {g : Graph} {n : ℕ} {a eta : ℝ}
    (all : Finset Offer) (T : Offer) (hG : NativeTerminalEndpoint n a all g)
    (fake : Edge) (hf : fake.1<fake.2) (hfn : fake.2<n) (hT : Eligible (fake::g) T)
    (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
    (pivot : OfferType (seedDisabledCatalog all g T))
    (hPrice : BannedPrivateUpper g (seedDisabledCatalog all g T) (nativeTerminalDepth n)
      (nativeTerminalDepth n) (lowerCommonD n) eta (2+2*(17*40))) :
    ActualOpenWedgeSixHost Unit (fake::g) (seedDisabledCatalog all g T) (nativeTerminalDepth n)
      (nativeTerminalDepth n) n 1 (faceEdges T) (extraSupport (faceEdges T)) (lowerCommonD n) eta where
  init := fun U hU=>eligible_fake_cons_of_real g fake U (seed_disabled_catalog_eligible all g T U hU)
  d₀ := Fintype.card (OfferType (seedDisabledCatalog all g T))
  label := (Fintype.equivFin _).symm
  pivot := Fintype.equivFin _ pivot
  a := openWedgeSeedRoot _ hT (roots 0)
  b := openWedgeSeedRoot _ hT (roots 1)
  c := openWedgeSeedRoot _ hT (roots 2)
  t₁ := t 0
  t₂ := t 1
  t₃ := t 2
  aCovers := open_wedge_seed_root_covers _ hT (roots 0)
  bCovers := open_wedge_seed_root_covers _ hT (roots 1)
  cCovers := open_wedge_seed_root_covers _ hT (roots 2)
  aParent := rfl
  bParent := rfl
  cParent := rfl
  aDepth := by change _+0≤_+1; omega
  bDepth := by change _+0≤_+1; omega
  cDepth := by change _+0≤_+1; omega
  canonical := by
    intro e he
    rw [List.toFinset_cons,Finset.mem_insert] at he
    rcases he with rfl|he
    · exact hf
    · exact hG.canonical e (List.mem_toFinset.mp he)
  seedInside := by
    rw [triangleSeed_same_edges]
    intro e he
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (eligible_iff_edges.mp hT _ (mem_faceEdges.mp he)),
      face_edge_endpoints he⟩
  enabled := seed_disabled_catalog_enabled all g T
  aSeed := by rw [open_wedge_seed_root_focus]; exact Finset.singleton_subset_iff.mpr (roots 0).property
  bSeed := by rw [open_wedge_seed_root_focus]; exact Finset.singleton_subset_iff.mpr (roots 1).property
  cSeed := by rw [open_wedge_seed_root_focus]; exact Finset.singleton_subset_iff.mpr (roots 2).property
  offers := (seedDisabledCatalog all g T).toFinset
  offersComplete := fun _=>List.mem_toFinset.mpr
  bound := by
    intro e he
    rw [List.toFinset_cons,Finset.mem_insert] at he
    rcases he with rfl|he
    · exact hfn
    · exact hG.bounded e he
  localPrice := real_parent_pair_price_on_augmented_host (fake_cons_real_subset g fake)
    (seed_disabled_catalog_eligible all g T) hPrice

end
end JSP960.TrueFourCycle
