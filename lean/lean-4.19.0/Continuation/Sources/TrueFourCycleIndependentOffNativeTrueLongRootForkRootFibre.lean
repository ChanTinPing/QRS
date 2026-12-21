module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkWeightedCoefficient
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def offLongRootOrientedPair (N l r : ℕ) (q : OffLongRootWheel N l r) : ℕ×ℕ :=
  ((q 0).val,(q ⟨l+1,by omega⟩).val)

def offLongRootOrientedFibre (N l r : ℕ) (G : Graph) (x s : ℕ) :
    Finset (OffLongRootWheel N l r) :=
  (offLongRootWheelRoster N l r G).filter (fun q=>offLongRootOrientedPair N l r q=(x,s))

/-- Exact fixed-orientation fibre; the two arms are not divided by 2.
There is still one common true physical graph in both arm factors. -/
theorem off_long_root_wheel_oriented_sum
    (N l r : ℕ) (G : Graph) (grad : Edge→ℝ) :
    (∑ q∈offLongRootWheelRoster N l r G,grad (offLongRootWheelEdge N l r q)) =
      ∑ xs∈(range N).product (range N),
        grad (edge xs.1 xs.2)*(offLongRootOrientedFibre N l r G xs.1 xs.2).card := by
  let R := offLongRootWheelRoster N l r G
  let o := offLongRootOrientedPair N l r
  let V := (range N).product (range N)
  have hTo : ∀ q∈R,o q∈V := by
    intro q _
    exact mem_product.mpr ⟨mem_range.mpr (q 0).isLt,mem_range.mpr (q ⟨l+1,by omega⟩).isLt⟩
  calc
    _ = ∑ xs∈V,∑ q∈R.filter (fun q=>o q=xs),grad (offLongRootWheelEdge N l r q) :=
      (Finset.sum_fiberwise_of_maps_to hTo _).symm
    _ = _ := by
      apply sum_congr rfl
      intro xs _
      have hLocal (q) (hq : q ∈ R.filter (fun q=>o q=xs)) :
          grad (offLongRootWheelEdge N l r q)=grad (edge xs.1 xs.2) := by
        have he := (mem_filter.mp hq).2
        change grad (edge (o q).1 (o q).2)=_
        rw [he]
      rw [Finset.sum_congr rfl hLocal,Finset.sum_const]
      simp [offLongRootOrientedFibre,R,o,nsmul_eq_mul,mul_comm]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
