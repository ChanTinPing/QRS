module

public import CriticalQueryTrueResidualForestChordActualPatternCount
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X]

def forestCleanJointMass (H : Finset X) (G : SimpleGraph X) (t : ForestShape)
    (F : Finset (ForestPosition t×ForestPosition t)) : ℝ :=
  (((forestLabelings H G t none).filter
    (fun f=>∀ ij∈F,forestCleanChord G t f ij.1 ij.2)).card:ℝ) /
      ((forestLabelings H G t none).card:ℝ)

omit [DecidableEq X] in
theorem forest_clean_powerset_exact (G : SimpleGraph X) (t : ForestShape)
    (f : ForestLabeling X t) (m : ℕ) :
    ((forestChordPairs t).powersetCard m).filter
      (fun F=>∀ ij∈F,forestCleanChord G t f ij.1 ij.2) =
      ((forestChordPairs t).filter (fun ij=>forestCleanChord G t f ij.1 ij.2)).powersetCard m := by
  ext F
  simp only [mem_filter,mem_powersetCard]
  constructor
  · rintro ⟨⟨hs,hm⟩,hc⟩
    exact ⟨fun x hx=>mem_filter.mpr ⟨hs hx,hc x hx⟩,hm⟩
  · rintro ⟨hs,hm⟩
    exact ⟨⟨fun x hx=>(mem_filter.mp (hs hx)).1,hm⟩,
      fun x hx=>(mem_filter.mp (hs hx)).2⟩

omit [DecidableEq X] in
/-- Exact binomial moment sum over distinct unordered chord witnesses.
No asymptotic probability or independence is used in the exchange. -/
theorem forest_clean_moment_witness_sum (H : Finset X) (G : SimpleGraph X)
    (t : ForestShape) (m : ℕ) :
    forestCleanChordMoment H G t m =
      ∑ F∈(forestChordPairs t).powersetCard m,forestCleanJointMass H G t F := by
  classical
  let A := forestLabelings H G t none
  let W := (forestChordPairs t).powersetCard m
  let P := fun (f : ForestLabeling X t) (F : Finset (ForestPosition t×ForestPosition t))=>∀ ij∈F,forestCleanChord G t f ij.1 ij.2
  have hc (f : ForestLabeling X t) :
      (Nat.choose (forestCleanChordNumber G t f) m :ℝ) =
        ∑ F∈W,if P f F then 1 else 0 := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
    unfold W P forestCleanChordNumber
    rw [forest_clean_powerset_exact,card_powersetCard]
  unfold forestCleanChordMoment forestExpect
  change ∑ f∈A,(1/(A.card:ℝ))*(Nat.choose (forestCleanChordNumber G t f) m :ℝ) = _
  simp only [hc,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro F hF
  have hE :
      (∑ f∈A,1/(A.card:ℝ)*(if P f F then 1 else 0))
        = ∑ f∈A.filter (fun f=>P f F),1/(A.card:ℝ) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro f hf
    by_cases h : P f F <;> simp [h]
  rw [hE,sum_const,nsmul_eq_mul]
  unfold forestCleanJointMass
  change _=(((A.filter (fun f=>P f F)).card:ℝ))/(A.card:ℝ)
  ring
end
end JSP960.CriticalQuery.FixedSample
