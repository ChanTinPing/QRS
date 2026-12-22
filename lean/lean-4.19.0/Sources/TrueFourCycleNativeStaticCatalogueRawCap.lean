module

public import TrueFourCycleNativeInitialBannedRows
public import BookJointSurvivalRawClock
@[expose] public section

/-! Raw cutoff for genuine routed continuations. At each actual
presentation call select a deterministic catalogue slot; the
clock in that slot is its original scoped center/replica key.
Any duplicate key is automatically excluded by strict decrease.
No union over the enormous complete address space is used. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped ENNReal
noncomputable section

def actualRawCatalogueSlots {C O Q : Type*} (catalogue : C→List O) (next : O→C) (key : O→Q)
    (B : ℕ) (c : C) (i : Fin B) : Option (Q×C) := by
  classical
  let s := (catalogue c).toFinset
  exact if h : i.val<s.card then
    let o := (s.equivFin.symm ⟨i.val,h⟩).val
    some (key o,next o)
  else none

theorem actual_raw_catalogue_slot_exists {C O Q : Type*}
    (catalogue : C→List O) (next : O→C) (key : O→Q)
    (B : ℕ) (c : C) (o : O) (ho : o∈catalogue c)
    (hW : (by classical exact (catalogue c).toFinset.card)≤B) :
    ∃ j : Fin B,actualRawCatalogueSlots catalogue next key B c j=some (key o,next o) := by
  classical
  let s := (catalogue c).toFinset
  let u := s.equivFin ⟨o,List.mem_toFinset.mpr ho⟩
  let v := Fin.castLE hW u
  refine ⟨v,?_⟩
  have hV : v.val<s.card := u.isLt
  unfold actualRawCatalogueSlots
  change (if h : v.val<s.card then
      let a := (s.equivFin.symm ⟨v.val,h⟩).val
      some (key a,next a) else none)=some (key o,next o)
  rw [dite_eq_left hV]
  have hEq : (⟨v.val,hV⟩ : Fin s.card)=u := rfl
  simp [hEq,u]

set_option maxHeartbeats 2400000 in
theorem actual_raw_catalogue_cutoff_mass
    {C O Q : Type*} [Fintype Q]
    (catalogue : C→List O) (next : O→C) (key : O→Q) (Good : C→Prop)
    (B : ℕ) (hW : ∀ c,Good c → (by classical exact (catalogue c).toFinset.card)≤B)
    (hG : ∀ c,Good c → ∀ a∈catalogue c,Good (next a))
    {R : ℕ} (root : Fin R→C) (hRoot : ∀ a,Good (root a)) (t : Fin R→ℝ) (d : ℕ) :
    PriorityClockLaw.clockMeasure clockMeasure
      {x : Q→ℝ | ∃ a,RawReach (x∘key) catalogue next d (root a) (t a)}≤
      ((R*B^d : ℕ):ℝ≥0∞)*(d.factorial:ℝ≥0∞)⁻¹ := by
  classical
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let : NullSingletonClass clockMeasure := by unfold clockMeasure; infer_instance
  let slot := actualRawCatalogueSlots catalogue next key B
  have hEncode (x : Q→ℝ) (d : ℕ) (c : C) (hc : Good c) (s : ℝ)
      (h : RawReach (x∘key) catalogue next d c s) :
      ∃ is : List (Fin B),∃ cs : List Q,is.length=d ∧ rawWalk slot c is=some cs ∧
        cs.Pairwise (fun i j=>x j<x i) ∧ ∀ a∈cs,x a<s := by
    induction d generalizing c s with
    | zero =>
      exact ⟨[],[],rfl,rfl,List.Pairwise.nil,by simp⟩
    | succ d ih =>
      obtain ⟨o,ho,ht,hh⟩ := h
      obtain ⟨j,hj⟩ := actual_raw_catalogue_slot_exists catalogue next key B c o ho (hW c hc)
      obtain ⟨is,cs,hL,hR,hOrd,hAll⟩ := ih (next o) (hG c hc o ho) ((x∘key) o) hh
      refine ⟨j::is,key o::cs,by simp [hL],?_,List.Pairwise.cons hAll hOrd,?_⟩
      · exact show rawWalk slot c (j::is)=some (key o::cs) by
          simp only [rawWalk,show slot c j=some (key o,next o) from hj,hR]
      · intro a ha
        rcases List.mem_cons.mp ha with rfl|ha
        · exact ht
        · exact (hAll a ha).trans ht
  refine (measure_mono (t:=decreasingWalkEvent root slot d) ?_).trans
    (static_walk_raw_depth_bound clockMeasure root slot d)
  rintro x ⟨a,ha⟩
  obtain ⟨is,cs,hL,hR,hTime,_⟩ := hEncode x d (root a) (hRoot a) (t a) ha
  exact ⟨a,is,cs,hL,hR,hTime⟩

end
end JSP960.TrueFourCycle

