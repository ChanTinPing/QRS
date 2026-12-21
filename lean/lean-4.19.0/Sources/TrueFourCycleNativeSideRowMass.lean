module

public import TrueFourCycleNativeSideCatalog
public import BookSingleSurvivalPreparedCalibration
@[expose] public section

/-! A private query inside one untouched attachment excludes the
finitely many named onward spine tips only at its first row. All
offshoot descendants then run the ordinary private recursion.
The loss is the product of the removed *failure* factors, not a
global monotonicity assertion about greedy acceptance. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Eager
open JSP960.BookSingleSurvival.CompetitionConditioning JSP960.BookSingleSurvival.CandidateIntegral
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.Replay
open JSP960.BookSingleSurvival.CompetitionCones
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section

variable {R : Type*} [Fintype R] {g : Graph} {os : List Offer} {B : ℕ}
local instance : DecidableEq (Address R g os B) := Classical.decEq _

def firstRowPassMass (_c : Call R g os B) (row : List (Address R g os B))
    (j : ℕ) (s : ℝ) : ℝ≥0∞ :=
  (JSP960.PriorityClockLaw.clockMeasure clockMeasure)
    {get | ((scanner (fun a=>catalog (nextCall a)) (j+1) s row).run get).2=true}

theorem first_row_pass_mass_exact (c : Call R g os B) (row : List (Address R g os B))
    (hRow : row⊆catalog c) (j : ℕ) (hCap : c.history.back.length+j≤B) (s : ℝ) :
    firstRowPassMass c row j s=∏ a∈row.toFinset,failMass a j s := by
  classical
  let A := {a // a∈row}
  let a : A→Address R g os B := Subtype.val
  have hcall (x : A) : (a x).1=c := (catalog_mem.mp (hRow x.property)).1
  have hDis (x y : A) (hn : x≠y) : Disjoint (Cone (a x)) (Cone (a y)) := by
    have hT : (a x).2≠(a y).2 := by
      intro h
      exact hn (Subtype.ext (Prod.ext ((hcall x).trans (hcall y).symm) h))
    apply two_competitors_disjoint (pre:=c.history.back.reverse) (tail:=[]) (extra:=[])
      (a x) (a y) (a x).2 (a y).2
    · unfold word; rw [hcall x]
    · unfold word; rw [hcall y]
    · exact hT
  have hc (x : A) : (a x).1.history.back.length+j≤B := by simpa only [hcall x] using hCap
  have he : {get : Address R g os B→ℝ |
    ((scanner (fun a=>catalog (nextCall a)) (j+1) s row).run get).2=true} =
      {get | ∀ x : A, get (a x)<s→((callScan (nextCall (a x)) j (get (a x))).run get).2=false} := by
    ext get
    change ((scanner _ (j+1) s row).run get).2=true↔_
    rw [scanner_succ_survives_iff]
    exact ⟨fun h x=>h _ x.property,fun h x hx=>h ⟨x,hx⟩⟩
  have hProb : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  unfold firstRowPassMass JSP960.PriorityClockLaw.clockMeasure
  rw [he,fixed_cutoff_factorization clockMeasure a hDis (fun _=>j) hc (fun _=>s)]
  rw [Finset.prod_subtype row.toFinset (fun _ => List.mem_toFinset) (fun a => failMass a j s)]
  apply Finset.prod_congr rfl
  intro x _
  exact (local_failure_integral clockMeasure a hDis (fun _=>j) hc (fun _=>s) x).trans
    (raw_failure_complement clockMeasure (a x) j (hc x) s).symm

/-- Comparison without division and valid even when the survival event
itself has tiny probability: every omitted factor needs a uniform
lower bound, not the whole survival probability. -/
theorem first_row_pass_mass_pays_omitted_factors (c : Call R g os B)
    (row : List (Address R g os B)) (hRow : row⊆catalog c) (j : ℕ)
    (hCap : c.history.back.length+j≤B) (s : ℝ) (w : ℝ≥0∞)
    (hW : ∀ a∈(catalog c).toFinset \ row.toFinset,w≤failMass a j s) :
    w^((catalog c).toFinset \ row.toFinset).card*firstRowPassMass c row j s≤
      callMass c (j+1) s := by
  classical
  let A := (catalog c).toFinset
  let S := row.toFinset
  have hSA : S⊆A := fun a ha=>List.mem_toFinset.mpr (hRow (List.mem_toFinset.mp ha))
  rw [first_row_pass_mass_exact c row hRow j hCap s,full_factors c j hCap s]
  rw [←Finset.prod_const]
  exact (mul_le_mul_right' (Finset.prod_le_prod' hW) _).trans_eq (Finset.prod_sdiff hSA)

end
end JSP960.TrueFourCycle

