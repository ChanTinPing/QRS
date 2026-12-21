module

public import Response.Regular.ExteriorBound
@[expose] public section

noncomputable section
namespace Response.Regular
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def deltaFlag (f : A × B → Bool → Bool → ℝ) (s t : Bool) (x : A × B) :=
  mixedDifference (f x) s t

theorem signed_charge (I : Finset A) (J : Finset B) (f : A × B → Bool → Bool → ℝ)
    {M : ℝ} (hm : 1 ≤ M) :
    let b := deltaFlag f true false
    let c := deltaFlag f false true
    let d := deltaFlag f true true
    chargedSite Prod.fst Prod.snd I J f M ≤
      retainedSite Prod.fst Prod.snd I J f + (selectedLine I b + selectedCells I J b)
        + (selectedColumn J c + selectedCells I J c) + selectedCells I J d := by
  intro b c d
  let a := deltaFlag f false false
  obtain ⟨u,m,e⟩ := charge_dual (slotStamp Prod.fst Prod.snd I J)
    (stampMass Prod.fst Prod.snd I J f) pinArity hm
  let X := fun x : A × B => if x.1 ∈ I ∨ x.2 ∈ J then 0 else a x
  let Y := fun x : A × B => if x.1 ∈ I ∧ x.2 ∉ J then b x*u ({x.1},∅) else 0
  let Z := fun x : A × B => if x.2 ∈ J ∧ x.1 ∉ I then c x*u (∅,{x.2}) else 0
  let W := fun x : A × B => if x.1 ∈ I ∧ x.2 ∈ J then d x*u ({x.1},{x.2}) else 0
  have eq : chargedSite Prod.fst Prod.snd I J f M =
      (∑ x, X x)*u (∅,∅) + (∑ x, Y x) + (∑ x, Z x) + ∑ x, W x := by
    rw [chargedSite,e,Finset.sum_mul,← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x.1 ∈ I <;> by_cases k : x.2 ∈ J <;>
      simp [stampMass,slotStamp,stamp,h,k,X,Y,Z,W,a,b,c,d,deltaFlag]
  rw [eq]
  refine (abs_le.mp (show |(∑ x, X x)*u (∅,∅) + (∑ x, Y x) + (∑ x, Z x) + ∑ x, W x| ≤ _
    from ?_)).2
  refine (abs_add_le _ _).trans (add_le_add ?_
    (selected_cells_bound I J d (fun x => u ({x.1},{x.2})) (fun _ => m _)))
  refine (abs_add_le _ _).trans (add_le_add ?_
    (selected_col_only I J c (fun j => u (∅,{j})) (fun _ => m _)))
  refine (abs_add_le _ _).trans (add_le_add ?_
    (selected_row_only I J b (fun i => u ({i},∅)) (fun _ => m _)))
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (m _)

end Response.Regular
