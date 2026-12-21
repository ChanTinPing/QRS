module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeExcessHost
public import TrueFourCycleOpenWedgeRawComparison
@[expose] public section

/-! Dirty-case coverage for the identical ordered six-sweep scan.
The moderate event pays its stamped pivot only when the active root
derivative does not vanish. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def openWedgeSixExcess {Root : Type*} {g : Graph} {os : List Offer}
    {B D n a : ℕ} {seed : Finset Edge} {seen : Finset ℕ} {d eta : ℝ}
    (A : ActualOpenWedgeSixHost Root g os B D n a seed seen d eta)
    (x : OfferType os×Fin 2→ℝ) : ℕ :=
  let P := actualPresentation Root g os B A.init
  (extraSnapshot P seed seen (mixedTrace P D
    (actualSixCanonicalJobs A.init A.label A.pivot x A.a A.b A.c A.t₁ A.t₂ A.t₃))).card

def actualOpenWedgeDirty {Root : Type*} {g : Graph} {os : List Offer}
    {B D n a : ℕ} {seed : Finset Edge} {seen : Finset ℕ} {d eta : ℝ}
    (A : ActualOpenWedgeSixHost Root g os B D n a seed seen d eta) :
    Set (OfferType os×Fin 2→ℝ) :=
  (⋃ j : Fin 40,{x | 2≤j.val ∧ actualOpenWedgeSixModerate A j.val x}) ∪
    {x | actualOpenWedgeSixOverflow A x}

theorem open_wedge_excess_dirty_if_active {Root : Type*} {g : Graph} {os : List Offer}
    {B D n a : ℕ} {seed : Finset Edge} {seen : Finset ℕ} {d eta : ℝ}
    (A : ActualOpenWedgeSixHost Root g os B D n a seed seen d eta)
    (x : OfferType os×Fin 2→ℝ)
    (hO : A.offers=os.toFinset) (hRaw : seedSixRaw os D x) (hLarge : 2≤openWedgeSixExcess A x)
    (hActive : leftDiff A.pivot
      (braceScanRoot (actualPresentation Root g os B A.init) A.label D A.a A.t₁)
      (braceTape A.label x)≠0) : x∈actualOpenWedgeDirty A := by
  have hWalk : ∀ pick : Offer→Fin 2,¬rawOfferWalkWithin A.offers (rawReplicaPriority os x pick) D := by
    simpa only [hO] using hRaw.2
  by_cases hOverflow : 40≤openWedgeSixExcess A x
  · exact Or.inr ⟨hRaw.1,hWalk,hOverflow⟩
  · refine Or.inl (mem_iUnion.mpr ⟨⟨openWedgeSixExcess A x,by omega⟩,?_⟩)
    exact ⟨hLarge,hRaw.1,hWalk,hActive,rfl⟩

theorem literal_capped_open_wedge_signed_dirty_cover {g : Graph} {os : List Offer}
    {B D n a : ℕ} {seed : Finset Edge} {seen : Finset ℕ} {d eta : ℝ}
    (A : ActualOpenWedgeSixHost Unit g os B D n a seed seen d eta)
    (hO : A.offers=os.toFinset)
    (r : Fin 3→Call Unit g os B) (t : Fin 3→ℝ)
    (ha : r 0=A.a) (hb : r 1=A.b) (hc : r 2=A.c)
    (ht₀ : t 0=A.t₁) (ht₁ : t 1=A.t₂) (ht₂ : t 2=A.t₃)
    (x : RealKeys os Bool→ℝ) :
    let phys := A.label.symm
    let p := A.label A.pivot
    seedSixRaw os D (nativeFin2Tape x) →
    x∉openWedgeRawSmall A.init seed seen phys p D r t →
    literalNativeRawSixMark phys p D r t x≠0 →
    nativeFin2Tape x∈actualOpenWedgeDirty A := by
  classical
  intro phys p hRaw hBig hMark
  have hAct : leftDiff A.pivot
      (braceScanRoot (actualPresentation Unit g os B A.init) A.label D A.a A.t₁)
      (braceTape A.label (nativeFin2Tape x))≠0 := by
    intro hz
    apply hMark
    rw [literal_native_raw_mark_eq_capped_brace A.init]
    dsimp only [phys,p]
    simp only [Equiv.symm_apply_apply,Equiv.symm_symm]
    unfold activePassiveBrace
    rw [ha,ht₀,hz,zero_mul]
  have hSize : 2≤openWedgeSixExcess A (nativeFin2Tape x) := by
    have hSame : openWedgeSixExcess A (nativeFin2Tape x) =
      (extraSnapshot (actualPresentation Unit g os B A.init) seed seen
        (mixedTrace (actualPresentation Unit g os B A.init) D
          (List.ofFn (trueRawSixJob phys p r t x)))).card := by
      rw [true_raw_six_jobs_are_canonical A.init]
      dsimp only [openWedgeSixExcess,phys,p]
      simp only [Equiv.symm_apply_apply,Equiv.symm_symm,ha,hb,hc,ht₀,ht₁,ht₂]
    rw [hSame]
    by_contra! h
    exact hBig (by change _≤1; omega)
  exact open_wedge_excess_dirty_if_active A (nativeFin2Tape x) hO hRaw hSize hAct

end
end JSP960.TrueFourCycle
