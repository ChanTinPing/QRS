module

public import TrueFourCycleNativeLatePhysicalRowsCalibration
@[expose] public section

/-! A catalogue restriction can only reduce the available row
width, without any spectral, raw-depth or triangulation premise.
This gives the shared deterministic width for both tapes. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem real_endpoint_physical_subcatalogue_width {n : ℕ} {a : ℝ}
    {all : Finset Offer} {g : Graph} (hG : NativeTerminalEndpoint n a all g) (ha : 0≤a) (hn : 1≤n)
    (sub : Finset Offer) (hw : ∀ t∈sub,Eligible g t)
    (hSub : sub⊆(suffixCatalog all g).toFinset) :
    ∀ e,((physicalCatalog g sub hw).offers e).card≤sharedUpperRows n := by
  classical
  intro e
  let C := physicalCatalog g sub hw
  let s := C.offers e
  have hFin : s.image Subtype.val⊆incidence (suffixCatalog all g).toFinset e.val := by
    intro U hU
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hU
    exact Finset.mem_filter.mpr ⟨hSub p.property,(mem_physicalCatalog g sub hw p e).mp hp⟩
  rw [←Finset.card_image_of_injective s Subtype.val_injective]
  exact (Finset.card_le_card hFin).trans (hG.rows ha hn e.val)

end
end JSP960.TrueFourCycle
