module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshCompleteRowPrice
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Remove only the terminal fresh name, retaining both ordered
positive words and the real pivot. Taking an image is essential:
multiplicity from the name is restored exactly once, by h. -/
def offShortFreshActualUnmarkedPorts (N d L a b : ℕ) (G : Graph) (base : Offer)
    (shared : Bool) : Finset (Edge×(DegreeGateWord×DegreeGateWord)) :=
  (offShortActualFreshSelected N d 0 a b L 0 G base shared).image
    (fun z=>(z.1,z.2.1))

def offShortFreshActualPortsAtPivot (N d L a b : ℕ) (G : Graph) (base : Offer)
    (shared : Bool) (f : CutEdge G) : Finset (Edge×(DegreeGateWord×DegreeGateWord)) :=
  (offShortFreshActualUnmarkedPorts N d L a b G base shared).filter (fun z=>z.1=f.val)

/-- Actual local forcing for the restored fresh rows. The omitted
terminal type contributes one positive h, not two factors of h.
The (-u)^m and the common leading minus sign are outside this field. -/
def offShortFreshActualLocalField
    (N d L : ℕ) (G : Graph) (base : Offer) (h : ℝ)
    (m : ℕ) (f : CutEdge G) : ℝ :=
  h*h⁻¹^(m+1) * ∑ a∈(range (L+1)).filter (fun a=>a ≤ m ∧ m-a≤L),
    ((m.choose a:ℕ):ℝ)/(m.factorial:ℝ) *
      (∑ shared : Bool,((offShortFreshActualPortsAtPivot N d L a (m-a) G base shared f).card : ℝ))

/-- The exact restored local coefficient placed at an actual
physical pivot, before any signed matrix transport. -/
theorem off_short_fresh_actual_local_field_split
    (N d L : ℕ) (G : Graph) (base : Offer) (h : ℝ) (m : ℕ) (f : CutEdge G)
    (s : ℝ) :
    (-s)^m * offShortFreshActualLocalField N d L G base h m f =
    ∑ a∈(range (L+1)).filter (fun a=>a ≤ m ∧ m-a≤L),∑ shared : Bool,
      h*h⁻¹^(m+1)*(-1:ℝ)^m*(m.choose a:ℝ)*offFreshDividedPower m s*
        ((offShortFreshActualPortsAtPivot N d L a (m-a) G base shared f).card:ℝ) := by
  unfold offShortFreshActualLocalField offFreshDividedPower
  rw [←mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro shared _
  rw [neg_eq_neg_one_mul,mul_pow]
  ring

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
