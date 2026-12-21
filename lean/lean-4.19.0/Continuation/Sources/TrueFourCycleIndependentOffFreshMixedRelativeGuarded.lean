module

public import TrueFourCycleIndependentOffFreshFiniteLinkRowVolume
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix JSP960.TrueFourCycle
open scoped Classical BigOperators Matrix
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def offFreshMixedRelativeError (D q δ : ℝ) (R k : ℕ) : ℝ :=
  D*q^(k+1)+2*(R:ℝ)*δ+((k:ℝ)*2*(δ*3^k))

/-- Assemble fixed-link flatness from actual row error, local link
symmetry, and the genuine Euclidean residual norm. The degree
D enters only through the flat matrix and fixed spectral power. -/
theorem off_fresh_link_fixed_relative_guarded
    (B : Matrix I I ℝ) (δ q : ℝ) (hδ : 0≤δ) (hδ1 : δ≤1)
    (hq : 0≤q) (R k : ℕ) (hR : (R:ℝ)*δ≤1/2) (hk : k≤R)
    (D : ℝ) (hD : D=Fintype.card I) (hDp : 0<D)
    (hSym : ∀ x y,B x y=B y x)
    (hP : ∀ t x y,0≤(B^t) x y)
    (hRow : ∀ x, |(∑ y,B x y)-1|≤δ)
    (hSpec : ∀ x,vectorTwoNorm ((B-flatLinkMatrix) *ᵥ x)≤q*vectorTwoNorm x) :
    ∀ x y, |(B^(k+1)) x y-D⁻¹|≤offFreshMixedRelativeError D q δ R k / D := by
  intro x y
  let E := B-flatLinkMatrix
  have hFlat : ∀ y : I,(∑ x,flatLinkMatrix x y)=1 := by
    intro y
    simp only [flatLinkMatrix,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,←hD]
    exact mul_inv_cancel₀ hDp.ne'
  have hSymSum (w : I) : (∑ z,B z w)=∑ z,B w z := Finset.sum_congr rfl (fun z _=>hSym z w)
  have hSmall (w : I) : |∑ z,E z w|≤δ := by
    change |∑ z,(B z w-flatLinkMatrix z w)|≤δ
    rw [Finset.sum_sub_distrib,hFlat,hSymSum]
    exact hRow w
  have hCol (w : I) : columnAbs E w≤3 := by
    unfold columnAbs
    change (∑ z,|B z w-flatLinkMatrix z w|)≤3
    have hB0 (z : I) : 0≤B z w := by simpa only [pow_one] using hP 1 z w
    have hF0 (z : I) : 0≤flatLinkMatrix z w := by
      change 0≤(Fintype.card I:ℝ)⁻¹
      rw [←hD]
      positivity
    calc
      _ ≤ ∑ z,(B z w+flatLinkMatrix z w) := by
        apply Finset.sum_le_sum
        intro z _
        simpa only [sub_eq_add_neg,abs_neg,abs_of_nonneg (hB0 z),abs_of_nonneg (hF0 z)]
          using abs_add_le (B z w) (-flatLinkMatrix z w)
      _ = (∑ z,B w z)+1 := by rw [Finset.sum_add_distrib,hFlat,hSymSum]
      _ ≤ _ := by linarith only [(abs_le.mp (hRow w)).2,hδ1]
  have hRows := off_fresh_finite_link_row_volume B δ hδ hδ1 R hR hP hRow
  have hRowUpper j (hj : j<k) : |∑ z,(B^j) x z|≤2 := by
    rw [abs_of_nonneg (Finset.sum_nonneg (fun z _=>hP j x z))]
    have hR' := (abs_le.mp (hRows j (hj.le.trans hk) x)).2
    linarith only [hR,hR']
  have hAlg : B=flatLinkMatrix+E := by unfold E; abel
  have hF := off_fresh_fixed_link_relative_from_residual B E hAlg k x y δ
    (2*(R:ℝ)*δ) 2 3 q (by norm_num) (by norm_num) hq (hRows k hk x) hRowUpper hCol hSmall hSpec
  rw [←hD] at hF
  refine hF.trans_eq ?_
  unfold offFreshMixedRelativeError
  field_simp [hDp.ne'] 
  ring

#print axioms off_fresh_link_fixed_relative_guarded
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
