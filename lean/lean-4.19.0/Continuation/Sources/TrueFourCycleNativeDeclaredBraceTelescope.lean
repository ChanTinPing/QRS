module

public import TrueFourCycleNativeLateSignedCoreSum
public import TrueFourCycleNativeConePackBitAgreement
@[expose] public section

/-! Sum the entire signed logical pivot fibre, not absolute marker
probabilities. The output is the genuine three-root effective
covariance on one master occurrence array. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity MeasureTheory
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m d : ℕ}

set_option maxHeartbeats 10000000 in
theorem declared_effective_brace_sum_is_native_covariance [Fintype Root]
    (ban : Finset Offer) (phys : OfferType os≃Fin m)
    (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (q : ℕ) (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) :
    let I := EffectiveScopedBase g os B ban
    let P : Measure (I→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let W : Measure (ScopeKeys g os B ban Bool→ℝ) := PriorityClockLaw.clockMeasure clockMeasure
    let f (j : Fin 3) := nativeEffectivePathRead ban q (r j) (t j)
    (1/2:ℝ) * ∑ u : I,∫ x,declaredEffectiveCoreBrace ban phys localOrd q r t u x ∂W =
      (∫ x,f 0 x*(f 1 x*f 2 x) ∂P)-(∫ x,f 0 x ∂P)*(∫ x,f 1 x*f 2 x ∂P) := by
  classical
  intro I P W f
  let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
  let num := groupedClockOrdinal raw phys localOrd
  let F (j : Fin 3) := routedBraceScore ban num q (r j) (t j)
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have hM (j : Fin 3) : Measurable (F j) := measurable_routedBraceScore ban num q (r j) (t j)
  have hBound (j : Fin 3) (x : Fin d→ℝ) : |F j x|≤1 := by
    unfold F routedBraceScore
    cases routedBraceBit ban num q (r j) (t j) x <;> norm_num [pathBoolWeight]
  have hProd (x : Fin d→ℝ) : |F 1 x*F 2 x|≤1 := by
    rw [abs_mul,←one_mul (1:ℝ)]
    exact mul_le_mul (hBound 1 x) (hBound 2 x) (abs_nonneg _) zero_le_one
  have hCov := rootCov_eq_pivots clockMeasure (F 0) (fun x=>F 1 x*F 2 x)
    (hM 0) ((hM 1).mul (hM 2)) zero_le_one (hBound 0) hProd
  have hOrd₂ : MeasurePreserving (ordinalMasterTape num) W
      (PriorityClockLaw.clockMeasure (I:=Fin d×Bool) clockMeasure) :=
    clock_marginal_embedding _ (num.symm.prodCongr (Equiv.refl Bool)).toEmbedding
  have hOrd₁ : MeasurePreserving (fun x : I→ℝ=> x∘num.symm) P
      (PriorityClockLaw.clockMeasure (I:=Fin d) clockMeasure) :=
    clock_marginal_embedding _ num.symm.toEmbedding
  have hRead (j : Fin 3) (x : I→ℝ) : F j (x∘num.symm)=f j x := by
    unfold F f nativeEffectivePathRead routedBraceScore routedBraceBit
    have hEq : (x∘num.symm)∘num∘realRoutedEffectiveKey (Root:=Root) ban=
        x∘realRoutedEffectiveKey (Root:=Root) ban := by funext z; simp
    rw [hEq]
  have hOne (i : Fin 3) : rootMean clockMeasure (F i)=∫ x,f i x ∂P := by
    unfold rootMean
    rw [←hOrd₁.map_eq,integral_map hOrd₁.aemeasurable (hM i).aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall (hRead i))
  have hPair : rootMean clockMeasure (fun x=>F 1 x*F 2 x)=∫ x,f 1 x*f 2 x ∂P := by
    unfold rootMean
    rw [←hOrd₁.map_eq,integral_map hOrd₁.aemeasurable
      (f := fun x => F 1 x * F 2 x) ((hM 1).mul (hM 2)).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with x
    rw [hRead 1,hRead 2]
  have hTriple : rootMean clockMeasure (fun x=>F 0 x*(F 1 x*F 2 x))=
      ∫ x,f 0 x*(f 1 x*f 2 x) ∂P := by
    unfold rootMean
    rw [←hOrd₁.map_eq,integral_map hOrd₁.aemeasurable
      (f := fun x => F 0 x * (F 1 x * F 2 x)) ((hM 0).mul ((hM 1).mul (hM 2))).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with x
    rw [hRead 0,hRead 1,hRead 2]
  have hFibre (u : I) :
      (∫ x,declaredEffectiveCoreBrace ban phys localOrd q r t u x ∂W)=
      ∫ x,activePassiveBrace (num u) (F 0) (F 1) (F 2) x ∂PriorityClockLaw.clockMeasure clockMeasure := by
    rw [←hOrd₂.map_eq,integral_map hOrd₂.aemeasurable
      (measurable_activePassiveBrace (num u) _ _ _ (hM 0) (hM 1) (hM 2)).aestronglyMeasurable]
    rfl
  simp_rw [hFibre]
  have hSum := Equiv.sum_comp num (fun i : Fin d =>
    ∫ x,activePassiveBrace i (F 0) (F 1) (F 2) x ∂PriorityClockLaw.clockMeasure clockMeasure)
  rw [hSum]
  unfold rootCov at hCov
  rw [hOne 0,hPair,hTriple] at hCov
  rw [hCov]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold activePassiveBrace
  apply integral_congr_ae
  filter_upwards with x
  exact congrArg (fun z => leftDiff i (F 0) x * z) (pivotDiff_product i (F 1) (F 2) x).symm

end
end JSP960.TrueFourCycle
