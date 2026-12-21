module

public import TrueFourCycleEffectiveLinkMixing
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle
open scoped BigOperators Matrix
noncomputable section

/-- The flat block is inserted once; no commuting of B and E is used. -/
theorem off_fresh_flat_power_telescope {A : Type*} [Ring A] (B P E : A)
    (hB : B=P+E) (k : ℕ) :
    B^k=E^k+∑ j∈range k,B^(k-1-j)*P*E^j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hBase : B*E^k=E^(k+1)+P*E^k := by
      rw [hB,add_mul,pow_succ']
      exact add_comm _ _
    calc
      B^(k+1)=B*B^k := pow_succ' B k
      _ = B*E^k+∑ j∈range k,B*(B^(k-1-j)*P*E^j) := by
        rw [ih,mul_add,mul_sum]
      _ = (E^(k+1)+P*E^k)+∑ j∈range k,B^(k+1-1-j)*P*E^j := by
        rw [hBase]
        congr 1
        apply sum_congr rfl
        intro j hj
        have hkj : k+1-1-j=k-1-j+1 := by
          have H := mem_range.mp hj
          omega
        rw [hkj,pow_succ']
        simp only [mul_assoc]
      _ = _ := by
        rw [sum_range_succ]
        simp [add_assoc,add_left_comm,add_comm]

variable {I : Type*} [Fintype I]

/-- A flat insertion factors into the two honest row/column sums.
The column is the row only after applying the symmetry of E^j. -/
theorem off_fresh_flat_insert_entry (A C : Matrix I I ℝ) (v w : I) :
    (A*(flatLinkMatrix : Matrix I I ℝ)*C) v w =
      ((Fintype.card I:ℝ)⁻¹)*(∑ z,A v z)*(∑ z,C z w) := by
  have hA (z : I) : (A*(flatLinkMatrix : Matrix I I ℝ)) v z =
      ((Fintype.card I:ℝ)⁻¹)*(∑ y,A v y) := by
    rw [Matrix.mul_apply,mul_sum]
    apply sum_congr rfl
    intro y _
    rw [flatLinkMatrix,mul_comm]
  rw [Matrix.mul_apply,mul_sum]
  exact sum_congr rfl (fun z _=>by rw [hA])

#print axioms off_fresh_flat_power_telescope
#print axioms off_fresh_flat_insert_entry
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
