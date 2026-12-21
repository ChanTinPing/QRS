module

public import TrueFourCycleIndependentOffFreshFlatPowerTelescoping
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle
open scoped BigOperators Matrix
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- One frozen link, one chosen long-enough power. Use absolute row or
column errors only after inserting the rank-one flat kernel. The
residual E^(k+1) remains a separate pointwise spectral input. -/
theorem off_fresh_fixed_link_relative
    (B E : Matrix I I ℝ) (hB : B=flatLinkMatrix+E) (k : ℕ) (v w : I)
    (δ R C D : ℝ) (hR : 0≤R)
    (hRow : |(∑ z,(B^k) v z)-1|≤δ)
    (hRows : ∀ j<k, |∑ z,(B^j) v z|≤R)
    (hCol : ∀ j≤k,0<j → |∑ z,(E^j) z w|≤C)
    (hD : |(E^(k+1)) v w|≤D) :
    |(B^(k+1)) v w-(Fintype.card I:ℝ)⁻¹|≤
      D+(Fintype.card I:ℝ)⁻¹*(δ+(k:ℝ)*R*C) := by
  let ι : ℝ := (Fintype.card I:ℝ)⁻¹
  have hι : 0≤ι := by dsimp [ι]; positivity
  let f := fun j : ℕ => (B^(k+1-1-j)*(flatLinkMatrix : Matrix I I ℝ)*E^j) v w
  have hT : (B^(k+1)) v w=(E^(k+1)) v w+ f 0+ ∑ j∈range k,f (j+1) := by
    have H := congrArg (fun A : Matrix I I ℝ=>A v w)
      (off_fresh_flat_power_telescope B flatLinkMatrix E hB (k+1))
    change (B^(k+1)) v w =
      (E^(k+1)) v w + (∑ j∈range (k+1), B^(k+1-1-j)*(flatLinkMatrix : Matrix I I ℝ)*E^j) v w at H
    rw [Matrix.sum_apply] at H
    change (B^(k+1)) v w=(E^(k+1)) v w+∑ j∈range (k+1),f j at H
    rw [sum_range_succ'] at H
    linarith only [H]
  have hF : f 0=ι*(∑ z,(B^k) v z) := by
    change (B^(k+1-1-0)*(flatLinkMatrix : Matrix I I ℝ)*E^0) v w=_
    rw [off_fresh_flat_insert_entry]
    simp [ι,Matrix.one_apply]
  have hMain : |f 0-ι|≤ι*δ := by
    rw [hF,show ι*(∑ z,(B^k) v z)-ι=ι*((∑ z,(B^k) v z)-1) by ring,
      abs_mul,abs_of_nonneg hι]
    exact mul_le_mul_of_nonneg_left hRow hι
  have hRest (j : ℕ) (hj : j∈range k) : |f (j+1)|≤ι*R*C := by
    have hj' := mem_range.mp hj
    have hLess : k+1-1-(j+1)<k := by omega
    have H := hRows _ hLess
    have H' := hCol (j+1) (by omega) (by omega)
    change |(B^(k+1-1-(j+1))*(flatLinkMatrix : Matrix I I ℝ)*E^(j+1)) v w|≤_
    rw [off_fresh_flat_insert_entry,abs_mul,abs_mul]
    change |ι| * |∑ z,(B^(k+1-1-(j+1))) v z| * |∑ z,(E^(j+1)) z w|≤_
    rw [abs_of_nonneg hι,mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul H H' (abs_nonneg _) hR) hι
  have hSum : |∑ j∈range k,f (j+1)|≤(k:ℝ)*(ι*R*C) := by
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hRest).trans_eq (by simp))
  change |(B^(k+1)) v w-ι|≤_
  rw [hT]
  have hEq : (E^(k+1)) v w+f 0+(∑ j∈range k,f (j+1))-ι =
      ((E^(k+1)) v w+(f 0-ι))+(∑ j∈range k,f (j+1)) := by ring
  rw [hEq]
  refine (abs_add_le _ _).trans ?_
  calc
    _ ≤ (D+ι*δ)+(k:ℝ)*(ι*R*C) :=
      add_le_add ((abs_add_le _ _).trans (add_le_add hD hMain)) hSum
    _ = _ := by ring

#print axioms off_fresh_fixed_link_relative
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
