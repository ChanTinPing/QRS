module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkEndpointRepeatUnion
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Matrix
open scoped Classical BigOperators
noncomputable section

/-- Independent free positions of the three chronological blocks;
the common marked position is a single label, not two independent draws. -/
def offLongRootPositiveRepeatMass {I : Type*} [Fintype I]
    (P : Matrix I I ℝ) (s : I) (a b c : ℕ) : ℝ :=
  ∑ y : I, ∑ u : Fin a→I, ∑ v : Fin b→I, ∑ w : Fin c→I,
    offLongRootEndpointWordWeight P a s y u *
    offLongRootEndpointWordWeight P b y y v *
    offLongRootEndpointWordWeight P c y s w

theorem off_long_root_positive_repeat_matrix
    {I : Type*} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ)
    (s : I) (a b c : ℕ) :
    offLongRootPositiveRepeatMass P s a b c=
      ∑ y : I, (P^(a+1)) s y * (P^(b+1)) y y * (P^(c+1)) y s := by
  unfold offLongRootPositiveRepeatMass
  apply sum_congr rfl
  intro y _
  calc
    _ = ∑ u : Fin a→I,∑ v : Fin b→I,
        (offLongRootEndpointWordWeight P a s y u * offLongRootEndpointWordWeight P b y y v) *
          (P^(c+1)) y s := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      rw [←Finset.mul_sum,off_long_root_endpoint_word_sum]
    _ = ∑ u : Fin a→I, (offLongRootEndpointWordWeight P a s y u *
        (P^(b+1)) y y)*(P^(c+1)) y s := by
      apply sum_congr rfl
      intro u _
      rw [←Finset.sum_mul,←Finset.mul_sum,off_long_root_endpoint_word_sum]
    _ = _ := by
      rw [←Finset.sum_mul,←Finset.sum_mul,off_long_root_endpoint_word_sum]

/-- A collision with the initial label has no incoming free block.
The final closure is still not one of the collision positions. -/
def offLongRootInitialRepeatMass {I : Type*} [Fintype I]
    (P : Matrix I I ℝ) (s : I) (a b : ℕ) : ℝ :=
  ∑ u : Fin a→I,∑ v : Fin b→I,
    offLongRootEndpointWordWeight P a s s u * offLongRootEndpointWordWeight P b s s v

theorem off_long_root_initial_repeat_matrix
    {I : Type*} [Fintype I] [DecidableEq I] (P : Matrix I I ℝ)
    (s : I) (a b : ℕ) :
    offLongRootInitialRepeatMass P s a b=(P^(a+1)) s s*(P^(b+1)) s s := by
  unfold offLongRootInitialRepeatMass
  calc
    _ = ∑ u : Fin a→I,offLongRootEndpointWordWeight P a s s u * (P^(b+1)) s s := by
      apply sum_congr rfl
      intro u _
      rw [←Finset.mul_sum,off_long_root_endpoint_word_sum]
    _ = _ := by rw [←Finset.sum_mul,off_long_root_endpoint_word_sum]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
