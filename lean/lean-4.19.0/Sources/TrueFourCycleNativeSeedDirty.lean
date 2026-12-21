module

public import TrueFourCycleCanonicalSeedSixModerateUnion
public import TrueFourCycleCanonicalSeedSixOverflow
public import TrueFourCycleCanonicalSeedSixRaw
@[expose] public section

/-! The genuine signed summand cannot exceed one on a diagnostic.
All estimates here concern the actual six-query history and do not
identify its surviving zero/one-extra sector with a declared model. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.Visits
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity MeasureTheory Filter Set
open scoped BigOperators Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

private theorem abs_bit_difference {x y : ℝ} (hx : x=0 ∨ x=1) (hy : y=0 ∨ y=1) :
    |x-y|≤1 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num

private theorem real_bit_product {x y : ℝ} (hx : x=0 ∨ x=1) (hy : y=0 ∨ y=1) :
    x*y=0 ∨ x*y=1 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> norm_num

theorem active_passive_brace_abs_one {d : ℕ} (i : Fin d)
    (F G H : (Fin d→ℝ)→ℝ) (x : RawTwoTape d)
    (hF : ∀ y,F y=0 ∨ F y=1) (hG : ∀ y,G y=0 ∨ G y=1)
    (hH : ∀ y,H y=0 ∨ H y=1) :
    |activePassiveBrace i F G H x|≤1 := by
  unfold activePassiveBrace
  rw [←pivotDiff_product,abs_mul]
  exact (mul_le_mul (abs_bit_difference (hF _) (hF _))
    (abs_bit_difference (real_bit_product (hG _) (hH _)) (real_bit_product (hG _) (hH _)))
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem brace_scan_root_is_bit
    {g : Graph} {os : List Offer} {O C : Type*} {d : ℕ}
    (P : Presentation O C g os) (label : Fin d ≃ OfferType os) (k : ℕ) (a : C) (t : ℝ)
    (y : Fin d→ℝ) : braceScanRoot P label k a t y = 0 ∨ braceScanRoot P label k a t y = 1 := by
  unfold braceScanRoot
  cases (scannerVisits (P.catalog ∘ P.next) (queryClock label y ∘ P.kind) k t (P.catalog a)).2 <;>
    simp [pathBoolWeight]

def nativeSeedSixDirty (n : ℕ) (all : Finset Offer) (g : Graph) (T pivot : Offer)
    (roots : Fin 3 → {e // e∈faceEdges T}) (horizons : Fin 3→ℝ) :
    Set (OfferType (seedDisabledCatalog all g T)×Fin 2→ℝ) :=
  {x | ¬seedSixRaw (seedDisabledCatalog all g T) (nativeTerminalDepth n) x} ∪
    ((⋃ j : Fin 41,{x | 2≤j.val ∧ x∈nativeSeedSixModerate n all g T pivot roots horizons j.val}) ∪
      nativeSeedSixOverflow n all g T pivot roots horizons)

theorem true_dirty_six_covers_active_excess {n : ℕ} {all : Finset Offer} {g : Graph} {T : Offer} {a eta : ℝ}
    (hG : NativeTerminalEndpoint n a all g) (hT : Eligible g T)
    (roots : Fin 3 → {e // e ∈ faceEdges T}) (horizons : Fin 3 → ℝ)
    (pivot : OfferType (seedDisabledCatalog all g T))
    (hLocal : BannedPrivateUpper g (seedDisabledCatalog all g T) (nativeTerminalDepth n)
      (nativeTerminalDepth n) (lowerCommonD n) eta (2+2*(17*40)))
    (x : OfferType (seedDisabledCatalog all g T)×Fin 2→ℝ) :
    let A := nativeSeedSixHost all T hG hT roots horizons pivot hLocal
    let P := actualPresentation Unit g (seedDisabledCatalog all g T) (nativeTerminalDepth n) A.init
    let k := nativeTerminalDepth n
    let X := braceTape A.label x
    let J := actualSixCanonicalJobs A.init A.label A.pivot x A.a A.b A.c A.t₁ A.t₂ A.t₃
    let w := activePassiveBrace A.pivot (braceScanRoot P A.label k A.a A.t₁)
       (braceScanRoot P A.label k A.b A.t₂) (braceScanRoot P A.label k A.c A.t₃) X
    2≤(extraSnapshot P (faceEdges T) (extraSupport (faceEdges T)) (mixedTrace P k J)).card →
    w≠0 → x∈nativeSeedSixDirty n all g T pivot.val roots horizons := by
  intro A P k X J w hE hW
  have hLeft : leftDiff A.pivot (braceScanRoot P A.label k A.a A.t₁) X≠0 := by
    intro hZ
    apply hW
    unfold w activePassiveBrace
    rw [hZ,zero_mul]
  classical
  by_cases hR : seedSixRaw (seedDisabledCatalog all g T) (nativeTerminalDepth n) x
  · apply Or.inr
    let s := (extraSnapshot P (faceEdges T) (extraSupport (faceEdges T)) (mixedTrace P k J)).card
    by_cases hS : 40≤s
    · exact Or.inr ((native_seed_six_overflow_mk hG hT roots horizons pivot hLocal x).mp
        ⟨hR.1,hR.2,hS⟩)
    · apply Or.inl
      rw [mem_iUnion]
      refine ⟨⟨s,by omega⟩,?_⟩
      change 2≤s ∧ x∈nativeSeedSixModerate n all g T pivot.val roots horizons s
      exact ⟨hE,(native_seed_six_moderate_mk hG hT roots horizons pivot hLocal s x).mp
        ⟨hR.1,hR.2,hLeft,rfl⟩⟩
  · exact Or.inl hR

end
end JSP960.TrueFourCycle

