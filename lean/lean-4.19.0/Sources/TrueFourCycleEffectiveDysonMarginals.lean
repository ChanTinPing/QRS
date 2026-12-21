module

public import TrueFourCycleEffectiveDuhamelRemainderConversion
public import TrueFourCycleEffectiveDuhamelSpectralStep
public import TrueFourCycleEffectiveDysonDissipative
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Set
open scoped BigOperators RealInnerProductSpace
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

omit [Nonempty I] in
theorem effective_tm_mono (T : EffectiveEucEnd I) {a b : ℝ}
    (h : effectiveTwoMarginals T a) (hab : a≤b) : effectiveTwoMarginals T b :=
  ⟨fun i=>(h.1 i).trans hab, fun j=>(h.2 j).trans hab⟩

omit [Nonempty I] in
theorem effective_tm_add (S T : EffectiveEucEnd I) {a b : ℝ}
    (hS : effectiveTwoMarginals S a) (hT : effectiveTwoMarginals T b) :
    effectiveTwoMarginals (S+T) (a+b) := by
  have hh : effectiveOperatorMatrix (S+T) = effectiveOperatorMatrix S + effectiveOperatorMatrix T := by
    ext i j
    exact (effectiveOpEntryCLM i j).map_add S T
  refine ⟨fun i=>?_,fun j=>?_⟩
  · rw [hh,rowAbs]
    exact (Finset.sum_le_sum (fun j _=>abs_add_le _ _)).trans (by
      rw [Finset.sum_add_distrib]
      exact add_le_add (hS.1 i) (hT.1 i))
  · rw [hh,columnAbs]
    exact (Finset.sum_le_sum (fun i _=>abs_add_le _ _)).trans (by
      rw [Finset.sum_add_distrib]
      exact add_le_add (hS.2 j) (hT.2 j))

omit [Nonempty I] in
theorem effective_tm_finset {J : Type*} (S : Finset J) (F : J→EffectiveEucEnd I) (w : J→ℝ)
    (h : ∀ j∈S,effectiveTwoMarginals (F j) (w j)) :
    effectiveTwoMarginals (∑ j∈S,F j) (∑ j∈S,w j) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hZ : effectiveOperatorMatrix (0 : EffectiveEucEnd I) = 0 := by
      ext i j
      exact (effectiveOpEntryCLM i j).map_zero
    simp [effectiveTwoMarginals,hZ,rowAbs,columnAbs]
  | insert j S hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact effective_tm_add _ _ (h j (Finset.mem_insert_self _ _))
      (ih (fun k hk=>h k (Finset.mem_insert_of_mem hk)))

set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 50000

/-- For the actual signed ordered sum, the first J flat-perturbation
terms use ordinary row and column norms; only the remainder pays
Euclidean-to-entry dimension. Both clock orientations are covered. -/
theorem effective_dyson_two_marginals
    (right : Bool) (R : ℝ→EffectiveEucEnd I) (hR : Continuous R)
    {a b C r δ : ℝ} (hab : a≤b) (hC : 0≤C) (hr : 0≤r) (hδ : 0≤δ)
    (hW : ∀ t,‖(effectiveFlatProjection : EffectiveEucEnd I)+R t‖≤C)
    (hRr : ∀ t∈Icc a b,effectiveTwoMarginals (R t) r)
    (hRδ : ∀ t∈Icc a b,‖R t‖≤δ) (J : ℕ) :
    effectiveTwoMarginals
      (effectiveOrderedEvolution (A:=EffectiveEucEnd I) right a (fun t=>effectiveFlatProjection+R t) b)
      ((∑ k∈Finset.range J, (2*(b-a)*r)^k*2) +
        Real.sqrt (Fintype.card I : ℝ)*(((b-a)*δ)^J*Real.exp (δ*(b-a)))) := by
  letI : AddCommMonoid C(ℝ, EffectiveEucEnd I) := ContinuousMap.instAddCommMonoidOfContinuousAdd
  let P : EffectiveEucEnd I := effectiveFlatProjection
  let E : C(ℝ,EffectiveEucEnd I) := effectiveDysonCurve (A:=EffectiveEucEnd I) right a (fun t=>P+R t) (continuous_const.add hR) hC hW
  let f : C(ℝ,EffectiveEucEnd I) := effectiveFlatForwardCurve P a
  let L : C(ℝ,EffectiveEucEnd I) →+ C(ℝ,EffectiveEucEnd I) := effectiveDuhamelMap right P R hR a
  have hP : P*P=P := effective_flat_projection_idempotent
  have hPos (y : EuclideanSpace ℝ I) : (0:ℝ) ≤ inner y (P y) :=
    effective_flat_projection_inner_nonnegative y
  have hRate : 0≤2*(b-a)*r := mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hab)) hr
  have hSpec : 0≤(b-a)*δ := mul_nonneg (sub_nonneg.mpr hab) hδ
  have hOrd (k : ℕ) (t : ℝ) (ht : t∈Icc a b) :
      effectiveTwoMarginals ((effectiveDuhamelIterate L f k : C(ℝ,EffectiveEucEnd I)) t) ((2*(b-a)*r)^k*2) := by
    induction k generalizing t with
    | zero =>
      simp only [effectiveDuhamelIterate,pow_zero,one_mul,f,effectiveFlatForwardCurve]
      change effectiveTwoMarginals (effectiveFlatBackward P t a) 2
      unfold effectiveTwoMarginals
      change (∀ i, rowAbs (effectiveOperatorMatrix
        (effectiveFlatBackward (effectiveMatrixCLM (I:=I) flatLinkMatrix) t a)) i≤2) ∧ _
      rw [effective_operator_matrix_flat]
      exact ⟨effective_flat_matrix_row_bound ht.1, effective_flat_matrix_column_bound ht.1⟩
    | succ k ih =>
      let g := effectiveDuhamelIterate L f k
      have HH := effective_duhamel_ordinary_step right R g hR g.continuous ht.1 hr
        (show 0≤(2*(b-a)*r)^k*2 by positivity)
        (fun s hs=>hRr s ⟨hs.1,hs.2.trans ht.2⟩)
        (fun s hs=>ih s ⟨hs.1,hs.2.trans ht.2⟩)
      apply effective_tm_mono _ HH
      rw [pow_succ]
      have hDiff : 2*(t-a)*r≤2*(b-a)*r := by
        gcongr
        exact ht.2
      exact (mul_le_mul_of_nonneg_right hDiff (by positivity)).trans_eq (by ring)
  have hRem (k : ℕ) (t : ℝ) (ht : t∈Icc a b) :
      ‖(effectiveDuhamelIterate L E k : C(ℝ,EffectiveEucEnd I)) t‖≤((b-a)*δ)^k*Real.exp (δ*(b-a)) := by
    induction k generalizing t with
    | zero =>
      simp only [effectiveDuhamelIterate,pow_zero,one_mul]
      have HH := effective_ordered_evolution_dissipative right P R ht.1 hC hR hW hPos
        (fun s hs=>hRδ s ⟨hs.1,hs.2.trans ht.2⟩)
      exact HH.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hδ))
    | succ k ih =>
      let g := effectiveDuhamelIterate L E k
      have HH := effective_duhamel_spectral_step right P hP hPos R g hR g.continuous ht.1 hδ
        (show 0≤((b-a)*δ)^k*Real.exp (δ*(b-a)) by positivity)
        (fun s hs=>hRδ s ⟨hs.1,hs.2.trans ht.2⟩)
        (fun s hs=>ih s ⟨hs.1,hs.2.trans ht.2⟩)
      apply HH.trans
      rw [pow_succ]
      have hDiff : (t-a)*δ≤(b-a)*δ := mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) hδ
      exact (mul_le_mul_of_nonneg_right hDiff (by positivity)).trans_eq (by ring)
  have hJ := effective_actual_duhamel_finite_expansion right P hP R hR a C hC hW J
  have hJb := congrArg (fun g : C(ℝ,EffectiveEucEnd I) => g b) hJ
  change E b = _ at hJb
  simp only [ContinuousMap.add_apply,ContinuousMap.sum_apply] at hJb
  change effectiveTwoMarginals (E b) _
  rw [hJb]
  refine effective_tm_add _ _ (effective_tm_finset _ _ _ (fun k _=>hOrd k b ⟨hab,le_rfl⟩)) ?_
  exact effective_tm_mono _ (effective_operator_matrix_two_marginal_spectral _)
    (mul_le_mul_of_nonneg_left (hRem J b ⟨hab,le_rfl⟩) (Real.sqrt_nonneg _))

#print axioms effective_dyson_two_marginals
end
end JSP960.TrueFourCycle
