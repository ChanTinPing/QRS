module

public import TrueFourCycleNativeLateTetraExteriorCanonical
public import TrueFourCycleNativeEffectiveRawMarkedLoss
public import TrueFourCycleNativeInitialRawRosterTail
@[expose] public section

/-! Raw depth on the full physical catalogue read on a scope tape.
Both replicas are allowed at every step, even with a selector
depending arbitrarily on the full typed address. This covers all
six old selectors for every marked raw type at once. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open AnnotatedProgram MeasureTheory Set
open scoped ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

theorem raw_reach_address_selector_to_doubled {C O Q : Type*}
    (cat : C→List O) (next : O→C) (key : O→Q) (selector : O→Bool)
    (x : Q×Bool→ℝ) (q : ℕ) (c : C) (t : ℝ) :
    RawReach (fun a=>x (key a,selector a)) cat next q c t →
    RawReach (fun a : O×Bool=>x (key a.1,a.2))
      (bothRepCatalogue cat) (next∘Prod.fst) q c t := by
  induction q generalizing c t with
  | zero => exact id
  | succ q ih =>
    rintro ⟨u,hu,ht,hR⟩
    refine ⟨(u,selector u),?_,ht,ih _ _ hR⟩
    change (u,selector u)∈(cat c).flatMap _
    refine List.mem_flatMap.mpr ⟨u,hu,?_⟩
    cases selector u <;> simp

set_option maxHeartbeats 6900000 in
theorem actual_full_scoped_common_raw_cutoff
    (seed : Finset Edge) (ban : Finset Offer) (D : ℕ)
    (hw : ∀ T∈os.toFinset,Eligible g T)
    (hW : ∀ e,((physicalCatalog g os.toFinset hw).offers e).card≤D)
    {R : ℕ} (r : Fin R→Call Root g os B) (hRoot : ∀ j,supportedFocus (r j))
    (t : Fin R→ℝ) (q : ℕ) :
    let key := logicalMarkerOf (Root:=Root) (g:=g) (os:=os) (B:=B) seed ban
    PriorityClockLaw.clockMeasure clockMeasure
      {x : ScopeKeys g os B ban Bool→ℝ | ∃ j,∃ sx : Address Root g os B→Bool,
        RawReach (fun a=>x (key a,sx a)) catalog nextCall q (r j) (t j)}≤
        ((R*(6*D)^q:ℕ):ℝ≥0∞)*(q.factorial:ℝ≥0∞)⁻¹ := by
  classical
  intro key
  let C := Call Root g os B
  let O := Address Root g os B
  let Q := ScopeKeys g os B ban Bool
  have hWide (c : C) (hc : supportedFocus c) :
      (@List.toFinset _ (Classical.decEq _) (bothRepCatalogue catalog c)).card≤6*D := by
    have h0 : (@List.toFinset _ (Classical.decEq _) (bothRepCatalogue catalog c)).card≤
      2*(by classical exact (catalog c).toFinset.card) := by
      convert both_rep_catalogue_width catalog c using 2
      · ext z
        simp only [List.mem_toFinset]
      · congr 1
        ext z
        simp only [List.mem_toFinset]
    have hR : (by classical exact (catalog c).toFinset.card)≤3*D := by
      convert actual_supported_catalogue_width hw D hW c hc using 1
      congr 1
      ext z
      simp only [List.mem_toFinset]
    exact h0.trans (by simpa only [←Nat.mul_assoc] using Nat.mul_le_mul_left 2 hR)
  have h := actual_raw_catalogue_cutoff_mass (bothRepCatalogue catalog) (nextCall∘Prod.fst)
    (fun a : O×Bool => ((key a.1,a.2) : Q))
    supportedFocus (6*D) hWide (fun c hc a ha=>eager_child_supported a.1.1 a.1.2) r hRoot t q
  refine (measure_mono (t:={x : Q→ℝ | ∃ j,RawReach (fun a : O×Bool=>x (key a.1,a.2))
    (bothRepCatalogue catalog) (nextCall∘Prod.fst) q (r j) (t j)}) ?_).trans h
  rintro x ⟨j,selector,hR⟩
  exact ⟨j,raw_reach_address_selector_to_doubled catalog nextCall key selector x q (r j) (t j) hR⟩

end
end JSP960.TrueFourCycle
