module

public import TrueFourCycleIndependentOffFreshNativeMarkedCellRelative
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set Filter JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def offFreshSectorHomogeneous (h : ℝ) (l r k : ℕ) : ℝ :=
  (-1:ℝ)^(l+(r-k)) * (degreeGateModelQ h 1 * degreeGateForkMass h (l-k) (r-k) k 1)

/-- Sum a two-sided price on the literal marked roster without
taking absolute values of the leading alternating term. Allows a
signed external gradient; only the relative errors use |w|. -/
theorem off_fresh_native_sector_sum_compare
    (N d l r k : ℕ) (G : Graph) (a h err : ℝ)
    (w : DegreeGateHostMarkedObject → ℝ)
    (hAtom : ∀ z∈offFreshNativeMarkedSector N d l r k G,
      |degreeGateNativeMarkedCoefficient N d G 1 a z - offFreshSectorHomogeneous h l r k|≤err) :
    let R := offFreshNativeMarkedSector N d l r k G
    |(∑ z∈R,w z * degreeGateNativeMarkedCoefficient N d G 1 a z) -
      offFreshSectorHomogeneous h l r k * ∑ z∈R,w z| ≤
      err * ∑ z∈R,|w z| := by
  intro R
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro z hz
  have he : w z * degreeGateNativeMarkedCoefficient N d G 1 a z -
      offFreshSectorHomogeneous h l r k * w z =
      w z * (degreeGateNativeMarkedCoefficient N d G 1 a z - offFreshSectorHomogeneous h l r k) := by ring
  rw [he,abs_mul,mul_comm err (|w z|)]
  exact mul_le_mul_of_nonneg_left (hAtom z hz) (abs_nonneg _)

#print axioms off_fresh_native_sector_sum_compare
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
