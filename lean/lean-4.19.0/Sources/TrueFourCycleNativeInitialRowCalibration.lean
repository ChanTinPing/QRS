module

public import TrueFourCycleNativeInitialWordCount
public import TrueFourCycleNativeInitialRowWeight
@[expose] public section

/-! Uniform one-terminal-per-tag row envelopes at the initial
defect. A named row pays at most 4Q and a paired private row
at most 8Q². A tag with no private branch may use the empty
terminal word, so the same proof handles both pivot kinds. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} [Fintype Root] {g : Graph} {os : List Offer} {B : ℕ}

theorem actual_initial_named_retained_row_bound
    (hw : ∀ T∈os.toFinset,Eligible g T)
    (c : Call Root g os B) (hc : supportedFocus c)
    (q : ℕ) (hCap : c.history.back.length+q≤B)
    (endWord : List (OfferType os)) (t D : ℝ)
    (hD : 1024≤D) (ht : t∈Icc (0:ℝ) 1)
    (hCurve : (callMass c (q+1) t).toReal≤2*benchmark D t)
    (hClosed : let C := physicalCatalog g os.toFinset hw
      ∀ e p,p∈C.offers e→∀ s∈Icc (0:ℝ) 1,
        C.omit (C.depthHit q) e p s≤2*benchmark D s) :
    firstRowPassMass c (retainedSideCatalog {endWord} c) q t≤
      ENNReal.ofReal (4*benchmark D t) := by
  have h := actual_singleton_retained_row_uniform_envelope hw c hc q hCap
    (fun _ : Unit=>endWord) t D 2 hD (by norm_num) le_rfl ht hClosed hCurve
  simpa [(show range (fun _ : Unit=>endWord)={endWord} by ext x; simp),Fintype.card_unit,show (2:ℝ)*2=4 by norm_num] using h

theorem actual_initial_private_retained_row_bound
    (hw : ∀ T∈os.toFinset,Eligible g T)
    (a : Address Root g os B) (ha : a∈catalog a.1) (hc : supportedFocus a.1)
    (q : ℕ) (hCap : (nextCall a).history.back.length+q≤B)
    (endWord : List (OfferType os)) (t D : ℝ)
    (hD : 1024≤D) (ht : t∈Icc (0:ℝ) 1)
    (hClosed : let C := physicalCatalog g os.toFinset hw
      ∀ n∈({q,q+1}:Finset ℕ),∀ e p,p∈C.offers e→∀ s∈Icc (0:ℝ) 1,
        C.omit (C.depthHit n) e p s≤2*benchmark D s) :
    firstRowPassMass (nextCall a) (retainedSideCatalog {endWord} (nextCall a)) q t≤
      8*weightENN D t := by
  obtain ⟨e,f,hn,hF,hP,he,hf⟩ := actual_physical_child_pair_from_supported_row hw a.1 hc a ha
  have h := actual_fresh_paired_row_uniform_envelope hw _ e f a.2 hn hF hP he hf
    q hCap (fun _ : Unit=>endWord) t D 2 hD (by norm_num) le_rfl ht hClosed
  convert h using 1
  · rw [show range (fun _ : Unit=>endWord)={endWord} by ext x; simp]
  · simp only [Fintype.card_unit,pow_one]
    norm_num

end
end JSP960.TrueFourCycle

