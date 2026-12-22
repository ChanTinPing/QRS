module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkSignedClock
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped Classical BigOperators
noncomputable section

/-- Signed main term and positive relative error stay separate.
In particular, using the absolute clock to price the main term
would lose an entire width even in the zero-trunk case. -/
theorem off_native_true_long_root_signed_relative_budget
    (J L : ℕ) (hJL : 2*L≤J) (S μ η : ℝ) (hS : 0≤S) (hμ : 0≤μ) (hη : 0≤η)
    (K : ℕ×ℕ→ℝ)
    (hRel : ∀ w∈offNativeRootForkLongLengths J L, |K w-μ|≤μ*η) :
    |∑ w∈offNativeRootForkLongLengths J L,
        (offNativeSignedArm S w.1*offNativeSignedArm S w.2)*K w| ≤
      μ * |(∑ u∈range (J+1),(-2*S)^u/(u.factorial:ℝ)) -
        (offNativeSignedShortArmPoly L S)^2| + μ*η*Real.exp (2*S) := by
  let R := offNativeRootForkLongLengths J L
  let c (w : ℕ×ℕ) := offNativeSignedArm S w.1*offNativeSignedArm S w.2
  have hPos (n : ℕ) : |offNativeSignedArm S n|=S^n/(n.factorial:ℝ) := by
    unfold offNativeSignedArm
    rw [abs_div,abs_pow,abs_neg,abs_of_nonneg hS,Nat.abs_cast]
  have hAbs : (∑ w∈R,|c w|)≤Real.exp (2*S) := by
    have hSub : R⊆(range (J+1)) ×ˢ (range (J+1)) :=
      (filter_subset _ _).trans (filter_subset _ _)
    refine (sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _=>abs_nonneg _)).trans ?_
    simp only [c,abs_mul,hPos,Finset.sum_product,←mul_sum]
    rw [←sum_mul,show 2*S=S+S by ring,Real.exp_add]
    exact mul_le_mul (Real.sum_le_exp_of_nonneg hS _) (Real.sum_le_exp_of_nonneg hS _)
      (sum_nonneg fun _ _=>by positivity) (Real.exp_nonneg _)
  have hErr : |∑ w∈R,c w*(K w-μ)|≤μ*η*Real.exp (2*S) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ w∈R,μ*η * |c w| := by
        apply sum_le_sum
        intro w hw
        rw [abs_mul,mul_comm (μ*η)]
        exact mul_le_mul_of_nonneg_left (hRel w hw) (abs_nonneg _)
      _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left hAbs (mul_nonneg hμ hη)
  have hSplit :
      (∑ w∈R,c w*K w)=μ*(∑ w∈R,c w)+∑ w∈R,c w*(K w-μ) := by
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro w _
    ring
  rw [hSplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hμ]
  have hs := off_native_true_long_root_signed_clock J L hJL S
  change (∑ w∈R,c w)=_ at hs
  rw [hs]
  exact add_le_add_right hErr _

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
