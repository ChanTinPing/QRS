module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkWholePriceNormalize
public import TrueFourCycleIndependentOffNativeTrueLongRootForkDepthTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Real
open scoped Classical BigOperators
noncomputable section

theorem off_long_root_unsigned_clock_envelope (J L : ℕ) (S : ℝ) (hS : 0≤S) :
    (∑ p∈offNativeRootForkLongLengths J L,
      |offNativeSignedArm S p.1*offNativeSignedArm S p.2|)≤Real.exp (2*S) := by
  have hVal (p : ℕ×ℕ) :
      |offNativeSignedArm S p.1*offNativeSignedArm S p.2|=
          offNativeSignedArm (-S) p.1*offNativeSignedArm (-S) p.2 := by
    unfold offNativeSignedArm
    simp only [abs_mul,abs_div,abs_pow,abs_neg,abs_of_nonneg hS,neg_neg,
      Nat.abs_cast]
  have hR : offNativeRootForkLongLengths J L⊆offNativeRootForkTriangle J := by
    intro p hp
    unfold offNativeRootForkLongLengths at hp
    exact (mem_filter.mp hp).1
  calc
    _ ≤ ∑ p∈offNativeRootForkTriangle J,
        |offNativeSignedArm S p.1*offNativeSignedArm S p.2| :=
      Finset.sum_le_sum_of_subset_of_nonneg hR (fun _ _ _=>abs_nonneg _)
    _ = ∑ j∈range (J+1),(2*S)^j/(j.factorial:ℝ) := by
      simp_rw [hVal]
      rw [off_native_root_signed_triangle_poly, show -2*(-S)=2*S by ring]
    _ ≤ _ := by
      exact Real.sum_le_exp_of_nonneg (by positivity) _

theorem off_long_root_normal_horizon_exp (h : ℝ) (hh : 0<h) :
    Real.exp (2*(Real.log (1+2*h)/2))=1+2*h := by
  rw [show 2*(Real.log (1+2*h)/2)=Real.log (1+2*h) by ring]
  exact Real.exp_log (by positivity)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
