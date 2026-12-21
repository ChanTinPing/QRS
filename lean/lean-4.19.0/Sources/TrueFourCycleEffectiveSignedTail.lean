module

public import TrueFourCycleEffectiveLinkMixing
@[expose] public section

/-! The all-residual term in the true time-dependent link product is
controlled using only the Euclidean contraction at each individual
time. Resolving the first K steps then bounds a signed continuation
by its column budget without expanding its signs. -/
namespace JSP960.TrueFourCycle
open MeasureTheory
open scoped BigOperators Matrix
noncomputable section

variable {I T : Type*} [Fintype I] [DecidableEq I]

def vectorTwoNorm (v : I → ℝ) : ℝ := Real.sqrt (∑ i, (v i)^2)

omit [DecidableEq I] in
theorem abs_coordinate_le_vectorTwoNorm (v : I → ℝ) (i : I) :
    |v i| ≤ vectorTwoNorm v := by
  have hSq : (v i)^2 ≤ ∑ j, (v j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  simpa only [vectorTwoNorm,Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hSq

theorem vectorTwoNorm_single (j : I) : vectorTwoNorm (Pi.single j (1:ℝ)) = 1 := by
  unfold vectorTwoNorm
  simp [Pi.single_apply,Finset.sum_ite_eq']

theorem contracted_residual_product_vector
    (R : T → Matrix I I ℝ) {q : ℝ} (hq : 0 ≤ q)
    (hInner : ∀ t v, vectorTwoNorm (R t *ᵥ v) ≤ q*vectorTwoNorm v)
    (ls : List T) (v : I → ℝ) :
    vectorTwoNorm ((ls.map R).prod *ᵥ v) ≤ q^ls.length*vectorTwoNorm v := by
  induction ls with
  | nil => simp
  | cons t ls ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,← Matrix.mulVec_mulVec]
    exact (hInner t _).trans ((mul_le_mul_of_nonneg_left ih hq).trans_eq (by rw [pow_succ]; ring))

theorem contracted_residual_product_entry
    (R : T → Matrix I I ℝ) {q : ℝ} (hq : 0 ≤ q)
    (hInner : ∀ t v, vectorTwoNorm (R t *ᵥ v) ≤ q*vectorTwoNorm v)
    (ls : List T) (i j : I) : |(ls.map R).prod i j| ≤ q^ls.length := by
  have hh := contracted_residual_product_vector R hq hInner ls (Pi.single j (1:ℝ))
  rw [Matrix.mulVec_single_one,vectorTwoNorm_single,mul_one] at hh
  exact (abs_coordinate_le_vectorTwoNorm _ i).trans hh

theorem effective_time_link_entry_bound
    (A R : T → Matrix I I ℝ) (ls : List T) {L q : ℝ} (hL : 1 ≤ L) (hq : 0 ≤ q)
    (hEq : ∀ t, A t = R t + flatLinkMatrix)
    (hA : ∀ t i, rowAbs (A t) i ≤ L)
    (hR : ∀ t j, columnAbs (R t) j ≤ L)
    (hInner : ∀ t v, vectorTwoNorm (R t *ᵥ v) ≤ q*vectorTwoNorm v)
    (hK : q^ls.length ≤ (Fintype.card I : ℝ)⁻¹)
    (i j : I) :
    |(ls.map A).prod i j| ≤ (1+(ls.length:ℝ)*L^ls.length)*(Fintype.card I : ℝ)⁻¹ := by
  refine (time_ordered_link_entry_after_resolution A R ls hL hEq hA hR
    (fun i j => (contracted_residual_product_entry R hq hInner ls i j).trans hK) i j).trans_eq ?_
  ring

omit [DecidableEq I] in
theorem signed_link_tail_entry_from_resolving
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (F G : X → Matrix I I ℝ) {C P : ℝ} (hF : ∀ x i j, |F x i j| ≤ C)
    (hC : 0 ≤ C) (hG : ∀ x j, columnAbs (G x) j ≤ P) (i j : I) :
    |∫ x, (F x * G x) i j ∂μ| ≤ C*P*(μ Set.univ).toReal := by
  have hAbs := norm_integral_le_integral_norm (fun x => (F x * G x) i j) (μ := μ)
  simp only [Real.norm_eq_abs] at hAbs
  have hm : (∫ x, |(F x * G x) i j| ∂μ) ≤ ∫ _ : X,C*P ∂μ := by
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
      (integrable_const _)
    exact Filter.Eventually.of_forall (fun x =>
      (abs_mul_entry_le_column _ _ i j (hF x i)).trans (mul_le_mul_of_nonneg_left (hG x j) hC))
  exact hAbs.trans (hm.trans_eq (by rw [integral_const]; simp [Measure.real,smul_eq_mul,mul_comm]))

end
end JSP960.TrueFourCycle

