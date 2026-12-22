module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleNaturalMeanDecomposition
public import TrueFourCycleCanonicalSeedSixRaw
public import BookPrivateCavityUnitSupport
@[expose] public section

/-! On the diagonal-absent slice the full-off offer deletion removes
no live proposal. This is a pathwise statement before any average. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.RankPermutation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.CodegreeMomentAssembly
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem no_internal_live_triangle_of_missing_diagonals
    (g : Graph) (a v c d : ℕ) (hac : a≠c) (hvd : v≠d)
    (hAC : edge a c∉g) (hVD : edge v d∉g) (U : Offer)
    (h : faceVerts U⊆({a,v,c,d}:Finset ℕ)) : ¬Eligible g U := by
  intro hu
  have hnAC : ¬(a∈faceVerts U ∧ c∈faceVerts U) := fun hh=>
    hAC (eligible_iff_edges.mp hu _ (mem_faceEdges.mp
      (edge_mem_faceEdges_iff.mpr ⟨hh.1,hh.2,hac⟩)))
  have hnVD : ¬(v∈faceVerts U ∧ d∈faceVerts U) := fun hh=>
    hVD (eligible_iff_edges.mp hu _ (mem_faceEdges.mp
      (edge_mem_faceEdges_iff.mpr ⟨hh.1,hh.2,hvd⟩)))
  let a' := if a∈faceVerts U then a else c
  let v' := if v∈faceVerts U then v else d
  have hSmall : faceVerts U⊆({a',v'}:Finset ℕ) := by
    intro x hx
    have hx' := h hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx' ⊢
    rcases hx' with rfl|rfl|rfl|rfl
    · exact Or.inl (ite_eq_left hx).symm
    · exact Or.inr (ite_eq_left hx).symm
    · exact Or.inl (ite_eq_right (fun ha=>hnAC ⟨ha,hx⟩)).symm
    · exact Or.inr (ite_eq_right (fun hv=>hnVD ⟨hv,hx⟩)).symm
  have hCard : (faceVerts U).card=3 := by
    have hab := ne_of_lt U.ab
    have hbc := ne_of_lt U.bc
    have hac' := ne_of_lt (U.ab.trans U.bc)
    simp [faceVerts,hab,hbc,hac']
  have hTwo : ({a',v'}:Finset ℕ).card≤2 := by
    have hBound := Finset.card_insert_le a' ({v'}:Finset ℕ)
    simpa only [Finset.card_singleton] using hBound
  have hLe := Finset.card_le_card hSmall
  omega

theorem native_full_off_rank_is_on_of_missing_diagonals
    {n : ℕ} (all : Finset Offer) (g : Graph) (a v c d : Fin n)
    (hac : a≠c) (hvd : v≠d) (hAC : edge a.val c.val∉g) (hVD : edge v.val d.val∉g)
    (r : SuffixRanks all g) :
    nativeRimOffGraph all g a v c d r=suffixTerminal all g r := by
  unfold nativeRimOffGraph suffixTerminal terminalGraph
  apply congrArg (fun os : List Offer => (scan g os).1)
  change List.filter (fun U => !nativeRimInternal a v c d U) (rankList r) = rankList r
  apply List.filter_eq_self.mpr
  intro U hU
  have hMem : U∈suffixCatalog all g := by
    change U∈List.ofFn (fun j=>(r j).val) at hU
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hU
    exact List.mem_toFinset.mp (r j).property
  have hElig := c4_suffix_catalog_eligible all g U hMem
  have hn : ¬ faceVerts U⊆({a.val,v.val,c.val,d.val}:Finset ℕ) := fun hh=>
    (no_internal_live_triangle_of_missing_diagonals g a.val v.val c.val d.val
      (fun h=>hac (Fin.ext h)) (fun h=>hvd (Fin.ext h)) hAC hVD U hh) hElig
  simp [nativeRimInternal,hn]

theorem seed_disabled_catalog_eq_suffix_of_ineligible
    (all : Finset Offer) (g : Graph) (T : Offer) (hT : ¬Eligible g T) :
    seedDisabledCatalog all g T=suffixCatalog all g := by
  unfold seedDisabledCatalog trimOffers
  apply List.filter_eq_self.mpr
  intro U hU
  have hne : U≠T := by
    rintro rfl
    exact hT (c4_suffix_catalog_eligible all g _ hU)
  simp [hne]

end
end JSP960.TrueFourCycle
