module

public import Response.SATSign.FaceHighBlueMark
public import Response.SAT.Mix
@[expose] public section

/-! A one-point replacement uniformly in a deterministic background passes
to every finite number of iid marks, then to a Poisson total. -/
noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory
open Response.SAT
open Response.ER (UnitInterval Law)

def join (x y : Input) := pairWith mult (x,y)

theorem join_assoc (x y z : Input) : join x (join y z) = join (join x y) z := by
  apply Prod.ext <;> apply Subtype.ext <;> simp only [join,pairWith,mult,mul_assoc]

theorem join_right (x y z : Input) : join x (join y z) = join (join x z) y := by
  apply Prod.ext <;> apply Subtype.ext <;> simp only [join,pairWith,mult,mul_comm,mul_left_comm]

theorem join_cont (x : Input) : Continuous (join x) :=
  (pair_cont mult_cont).comp (continuous_const.prodMk continuous_id)

theorem join_int (f : Input → ℝ) (hf : Continuous f) (x : Input) (P Q : ChannelLaw) :
    Integrable (fun u : Input × Input => f (join x (join u.1 u.2)))
      (P.toMeasure.prod Q.toMeasure) :=
  compact_int ((hf.comp (join_cont x)).comp (pair_cont mult_cont))

theorem add_read (f : Input → ℝ) (hf : Continuous f) (x : Input) (P Q : ChannelLaw) :
    (∫ u, f (join x u) ∂(pushPair mult_cont P Q).toMeasure) =
    ∫ u : Input × Input, f (join x (join u.1 u.2)) ∂P.toMeasure.prod Q.toMeasure := by
  change (∫ u, f (join x u) ∂(coupled P Q).map (pairWith mult)) = _
  exact integral_map (pair_cont mult_cont).measurable.aemeasurable
    (show Continuous (fun u => f (join x u)) from hf.comp (join_cont x)).aestronglyMeasurable

theorem finite_replace {P Q : ChannelLaw} {f : Input → ℝ} (hf : Continuous f)
    (step : ∀ x, (∫ y, f (join x y) ∂P.toMeasure) ≤ ∫ y, f (join x y) ∂Q.toMeasure)
    (n : ℕ) (x : Input) :
    (∫ y, f (join x y) ∂(highWeightedBranch P n).toMeasure) ≤
      ∫ y, f (join x y) ∂(highWeightedBranch Q n).toMeasure := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    let R := highWeightedBranch P n
    let S := highWeightedBranch Q n
    change (∫ y, f (join x y) ∂(pushPair mult_cont R P).toMeasure) ≤
      ∫ y, f (join x y) ∂(pushPair mult_cont S Q).toMeasure
    rw [add_read _ hf, add_read _ hf]
    refine le_trans (b := ∫ u : Input × Input, f (join x (join u.1 u.2)) ∂R.toMeasure.prod Q.toMeasure) ?_ ?_
    · rw [integral_prod _ (join_int f hf x R P), integral_prod _ (join_int f hf x R Q)]
      apply integral_mono (join_int f hf x R P).integral_prod_left
        (join_int f hf x R Q).integral_prod_left
      intro u
      simp only [join_assoc]
      exact step (join x u)
    · rw [integral_prod_symm _ (join_int f hf x R Q), integral_prod_symm _ (join_int f hf x S Q)]
      apply integral_mono (join_int f hf x R Q).integral_prod_right
        (join_int f hf x S Q).integral_prod_right
      intro u
      simp only [join_right]
      exact ih (join x u)

theorem poisson_replace {P Q : ChannelLaw} {f : Input → ℝ} (hf : Continuous f)
    (step : ∀ x, (∫ y, f (join x y) ∂P.toMeasure) ≤ ∫ y, f (join x y) ∂Q.toMeasure)
    (d : ℝ) :
    (∫ y, f y ∂(highWeightedPoisson d P).toMeasure) ≤
      ∫ y, f y ∂(highWeightedPoisson d Q).toMeasure := by
  have one (y : Input) : join (fullValue,fullValue) y = y := by
    apply Prod.ext <;> apply Subtype.ext <;> simp only [join,pairWith,mult,fullValue,one_mul]
  refine hasSum_le ?_ (poisson_sum d (highWeightedBranch P) (compact_int hf))
    (poisson_sum d (highWeightedBranch Q) (compact_int hf))
  intro n
  apply mul_le_mul_of_nonneg_left _ (Response.ER.mass_nonneg (le_max_right _ _) _)
  simpa only [one] using finite_replace hf step n (fullValue,fullValue)

#print axioms poisson_replace
end Response.SATSign.Tagged
