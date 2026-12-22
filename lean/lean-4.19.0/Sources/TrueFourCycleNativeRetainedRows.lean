module

public import TrueFourCycleNativeRetainedIntegral
@[expose] public section

/-! Fixed-code late payment, now in terms of complete *rows* of
retained private calls in a common tape. Distinct competitors of a
row and all distinct rows are separated by word geometry. The dynamic
threshold at each row is its recorded predecessor gate clock. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Eager
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookSingleSurvival.CandidateIntegral JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open Set MeasureTheory
open scoped List ENNReal BigOperators
noncomputable section
variable {R : Type*} [Fintype R] {g : Graph} {os : List Offer} {B : ℕ}
local instance : DecidableEq (Address R g os B) := Classical.decEq _

def privateRowPass (row : List (Address R g os B)) (j : ℕ) (s : ℝ)
    (get : Address R g os B→ℝ) : Prop :=
  ((scanner (fun a=>catalog (nextCall a)) (j+1) s row).run get).2=true

omit [Fintype R] in
theorem private_row_pass_iff (row : List (Address R g os B)) (j : ℕ) (s : ℝ)
    (get : Address R g os B→ℝ) :
    privateRowPass row j s get ↔ ∀ a∈row,get a<s → rawFailed a j get :=
  scanner_succ_survives_iff _ _ _ _ _

set_option maxHeartbeats 1400000 in
theorem actual_retained_side_rows_pinned_clock_integral
    {J P : Type*} [Fintype J] [Fintype P]
    (c : J→Call R g os B) (gate : Set (List (OfferType os)))
    (fuel : J→ℕ) (hCap : ∀ j,(c j).history.back.length+fuel j≤B)
    (pin : P↪Address R g os B) (slot : J→P)
    (hPin : ∀ p,addressGateWord (pin p)∈gate)
    (hCovers : ∀ j,∃ w∈gate,callStem (c j)<+:w)
    (hSame : ∀ i j,i≠j→callStem (c i)=callStem (c j)→
      Disjoint (trueSideChoices (retainedSideCatalog gate) (c i))
        (trueSideChoices (retainedSideCatalog gate) (c j)))
    (F : Set (P→ℝ)) (hF : MeasurableSet F) :
    (JSP960.PriorityClockLaw.clockMeasure clockMeasure)
      {get | PinnedGateClocks pin get∈F ∧
        ∀ j,privateRowPass (retainedSideCatalog gate (c j)) (fuel j) (get (pin (slot j))) get} =
    ∫⁻ t in F,∏ j,firstRowPassMass (c j) (retainedSideCatalog gate (c j)) (fuel j) (t (slot j))
      ∂(JSP960.PriorityClockLaw.clockMeasure clockMeasure) := by
  classical
  let row j := retainedSideCatalog gate (c j)
  let I := Σ j : J,{a : Address R g os B // a∈row j}
  let a : I→Address R g os B := fun p=>p.2.val
  have hInj (i j : I) (hO : i.1=j.1) (hA : a i=a j) : i=j := by
    rcases i with ⟨i,x⟩
    rcases j with ⟨j,y⟩
    change i=j at hO
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext hA)
  have hCat (i : I) : a i∈retainedSideCatalog gate (c i.1) := i.2.property
  have hDis := actual_retained_candidate_cones_disjoint (fun i : I=>i.1) c gate a hCat hInj hCovers hSame
  have hCa (i : I) : (a i).1.history.back.length+fuel i.1≤B := by
    rw [(catalog_mem.mp (retainedSideCatalog_subset gate _ (hCat i))).1]
    exact hCap _
  have hP (p : P) (i : I) : pin p∉Cone (a i) :=
    retained_pinned_gate_outside_candidate (hCat i) (hPin p)
  have hEq : {get | PinnedGateClocks pin get∈F ∧
        ∀ j,privateRowPass (retainedSideCatalog gate (c j)) (fuel j) (get (pin (slot j))) get} =
      {get | PinnedGateClocks pin get∈F ∧
        ∀ i : I,get (a i)<get (pin (slot i.1)) → rawFailed (a i) (fuel i.1) get} := by
    ext get
    simp only [mem_ofPred_eq,private_row_pass_iff]
    exact and_congr_right fun _=>⟨fun h i=>h i.1 _ i.2.property,fun h j z hz=>h ⟨j,⟨z,hz⟩⟩⟩
  rw [hEq]
  refine (fixed_retained_private_competitor_product_integral a hDis
    (fun i : I=>fuel i.1) hCa pin hP (fun i : I=>slot i.1) F hF).trans ?_
  apply lintegral_congr
  intro t
  rw [Fintype.prod_sigma]
  apply Finset.prod_congr rfl
  intro j _
  have hc := first_row_pass_mass_exact (c j) (row j) (retainedSideCatalog_subset gate _) (fuel j) (hCap j)
    (t (slot j))
  refine (Eq.trans ?_ hc.symm)
  exact (Finset.prod_subtype (row j).toFinset (fun _=>List.mem_toFinset)
    (fun o=>failMass o (fuel j) (t (slot j)))).symm

end
end JSP960.TrueFourCycle

