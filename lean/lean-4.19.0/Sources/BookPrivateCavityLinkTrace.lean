import BookPrivateCavityLocalLinks

namespace JSP960.BookPrivateCavity
open scoped BigOperators

section Symmetric
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def cavitySymmetric (T : F →L[ℝ] F) : Prop :=
  ∀ x y : F, (inner x (T y) : ℝ) = inner (T x) y

theorem cavitySymmetric_pow {T : F →L[ℝ] F} (hT : cavitySymmetric T) (m : ℕ) :
    cavitySymmetric (T^m) := by
  induction m with
  | zero => intro x y; simp
  | succ m ih =>
    intro x y
    rw [pow_succ,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply, ih,
      hT ((T^m) x) y, ← ContinuousLinearMap.mul_apply, ← pow_succ', pow_succ,ContinuousLinearMap.mul_apply]

theorem symmetric_opNorm_sq {T : F →L[ℝ] F} (hT : cavitySymmetric T) :
    ‖T‖^2 = ‖T^2‖ := by
  apply le_antisymm
  · have hb : ‖T‖ ≤ Real.sqrt ‖T^2‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
      intro x
      have hsq : ‖T x‖^2 ≤ ‖T^2‖*‖x‖^2 := by
        calc
          _ = (inner x ((T^2) x) : ℝ) := by
            rw [show (T^2) x = T (T x) by simp [pow_two,ContinuousLinearMap.mul_apply], hT, real_inner_self_eq_norm_sq]
          _ ≤ ‖inner x ((T^2) x)‖ := Real.le_norm_self _
          _ ≤ ‖x‖*‖(T^2) x‖ := norm_inner_le_norm _ _
          _ ≤ ‖x‖*(‖T^2‖*‖x‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ = _ := by ring
      have hpos : 0 ≤ Real.sqrt ‖T^2‖ * ‖x‖ := by positivity
      have he : (Real.sqrt ‖T^2‖ * ‖x‖)^2 = ‖T^2‖*‖x‖^2 := by
        rw [mul_pow,Real.sq_sqrt (norm_nonneg _)]
      nlinarith [norm_nonneg (T x)]
    have hh := pow_le_pow_left₀ (norm_nonneg T) hb 2
    rwa [Real.sq_sqrt (norm_nonneg _)] at hh
  · exact norm_pow_le' T (by norm_num)

theorem symmetric_opNorm_dyadic {T : F →L[ℝ] F} (hT : cavitySymmetric T) (j : ℕ) :
    ‖T‖^(2^j) = ‖T^(2^j)‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, pow_mul ‖T‖, ih, symmetric_opNorm_sq (cavitySymmetric_pow hT _), ← pow_mul]


theorem symmetric_vector_dyadic {T : F →L[ℝ] F} (hT : cavitySymmetric T)
    (u : F) (hu : ‖u‖ = 1) (j : ℕ) :
    ‖T u‖^(2^j) ≤ ‖(T^(2^j)) u‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_mul ‖T u‖]
    refine (pow_le_pow_left₀ (by positivity) ih 2).trans ?_
    have hSym := cavitySymmetric_pow hT (2^j)
    rw [pow_mul]
    have he : ‖(T^(2^j)) u‖^2 = (inner u (((T^(2^j))^2) u) : ℝ) := by
      change ‖(T^(2^j)) u‖^2 = _
      rw [show ((T^(2^j))^2 : F →L[ℝ] F) u = (T^(2^j)) ((T^(2^j)) u) by
        simp [pow_two,ContinuousLinearMap.mul_apply],hSym,real_inner_self_eq_norm_sq]
    rw [he]
    exact (Real.le_norm_self _).trans (by simpa only [hu,one_mul] using
      (norm_inner_le_norm u (((T ^ (2 ^ j)) ^ 2) u)))

theorem orthogonal_two_bessel (u v x : F) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : (inner u v : ℝ) = 0) :
    (inner u x : ℝ)^2 + (inner v x : ℝ)^2 ≤ ‖x‖^2 := by
  let a : ℝ := inner u x
  let b : ℝ := inner v x
  have h := sq_nonneg ‖x - a • u - b • v‖
  have hs₁ : (inner u u : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq,hu]; norm_num
  have hs₂ : (inner v v : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq,hv]; norm_num
  have h' : (inner (x - a • u - b • v) (x - a • u - b • v) : ℝ) =
      ‖x‖^2 - a^2 - b^2 := by
    have hx₁ : (inner x u : ℝ) = a := real_inner_comm u x
    have hx₂ : (inner x v : ℝ) = b := real_inner_comm v x
    have hvu : (inner v u : ℝ) = 0 := (real_inner_comm u v).trans huv
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      hs₁,hs₂,huv,hvu,hx₁,hx₂,real_inner_self_eq_norm_sq,norm_smul,hu,hv,mul_one,
      Real.norm_eq_abs,sq_abs]
    change _ = ‖x‖^2 - a^2 - b^2
    ring
  rw [real_inner_self_eq_norm_sq] at h'
  linarith

end Symmetric


section Finite
variable {R : Type*} [Fintype R] [DecidableEq R]

abbrev EucOp (R : Type*) [Fintype R] := EuclideanSpace ℝ R →L[ℝ] EuclideanSpace ℝ R

noncomputable def squaredFrobenius (A : EucOp R) : ℝ :=
  ∑ i, ‖A (EuclideanSpace.single i 1)‖^2

noncomputable def cavityTrace (A : EucOp R) : ℝ :=
  ∑ i, (A (EuclideanSpace.single i 1)) i

omit [DecidableEq R] in
theorem euclidean_norm_sq (u : EuclideanSpace ℝ R) : ‖u‖^2 = ∑ i, (u i)^2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg ‖u i‖))]
  simp only [Real.norm_eq_abs,sq_abs]

theorem coordinate_frobenius_pair (A : EucOp R) (hA : cavitySymmetric A)
    (u v : EuclideanSpace ℝ R) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : (inner u v : ℝ) = 0) :
    ‖A u‖^2 + ‖A v‖^2 ≤ squaredFrobenius A := by
  simp only [euclidean_norm_sq, squaredFrobenius, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hu' : (A u) i = (inner u (A (EuclideanSpace.single i 1)) : ℝ) := by
    rw [← real_inner_comm u _, ← hA]
    simp [EuclideanSpace.inner_single_left]
  have hv' : (A v) i = (inner v (A (EuclideanSpace.single i 1)) : ℝ) := by
    rw [← real_inner_comm v _, ← hA]
    simp [EuclideanSpace.inner_single_left]
  rw [hu',hv',← euclidean_norm_sq]
  exact orthogonal_two_bessel u v _ hu hv huv

theorem squaredFrobenius_trace_pow (A : EucOp R) (hA : cavitySymmetric A) (m : ℕ) :
    squaredFrobenius (A^m) = cavityTrace (A^(2*m)) := by
  have h := cavitySymmetric_pow hA m
  unfold squaredFrobenius cavityTrace
  apply Finset.sum_congr rfl
  intro i _
  rw [show 2*m = m*2 by omega, pow_mul]
  rw [show ((A^m)^2 : EucOp R) (EuclideanSpace.single i 1) =
    (A^m) ((A^m) (EuclideanSpace.single i 1)) by simp [pow_two,ContinuousLinearMap.mul_apply]]
  rw [← real_inner_self_eq_norm_sq,← h]
  simp [EuclideanSpace.inner_single_left]

theorem dyadic_trace_controls_orthogonal (A : EucOp R) (hA : cavitySymmetric A)
    (u v : EuclideanSpace ℝ R) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : (inner u v : ℝ) = 0) (j : ℕ) :
    ‖(A^(2^j)) u‖^2 + ‖A v‖^(2^(j+1)) ≤ cavityTrace (A^(2^(j+1))) := by
  have hPair := coordinate_frobenius_pair (A^(2^j)) (cavitySymmetric_pow hA _) u v hu hv huv
  rw [squaredFrobenius_trace_pow A hA] at hPair
  rw [show 2*(2^j) = 2^(j+1) by rw [pow_succ,Nat.mul_comm]] at hPair
  rw [show ‖A v‖ ^ (2^(j+1)) = (‖A v‖ ^ (2^j))^2 by rw [pow_succ (2:ℕ),pow_mul]]
  exact (add_le_add_left
    (pow_le_pow_left₀ (by positivity) (symmetric_vector_dyadic hA v hv j) 2) _).trans hPair


noncomputable def averageProjection (u : EuclideanSpace ℝ R) : EucOp R :=
  ((innerSL ℝ) u).smulRight u

omit [DecidableEq R] in
@[simp] theorem averageProjection_apply (u x : EuclideanSpace ℝ R) :
    averageProjection u x = (inner u x : ℝ) • u := rfl

theorem centered_norm_of_trace (A : EucOp R) (hA : cavitySymmetric A)
    (u : EuclideanSpace ℝ R) (hu : ‖u‖ = 1) (j : ℕ) {η β ℓ : ℝ}
    (hη : 0 ≤ η) (hβ : 0 ≤ β) (hℓ : 0 ≤ ℓ)
    (hApprox : ‖A u-u‖ ≤ η) (hLead : ℓ ≤ ‖(A^(2^j)) u‖)
    (hTrace : cavityTrace (A^(2^(j+1))) ≤ ℓ^2 + β^(2^(j+1))) :
    ‖A - averageProjection u‖ ≤ η + β := by
  have horth (v : EuclideanSpace ℝ R) (hv : ‖v‖ = 1)
      (huv : (inner u v : ℝ) = 0) : ‖A v‖ ≤ β := by
    have h := (dyadic_trace_controls_orthogonal A hA u v hu hv huv j).trans hTrace
    have h2 := pow_le_pow_left₀ hℓ hLead 2
    exact le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^(j+1) ≠ 0) hβ (by linarith)
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hη hβ)
  intro x
  let c : ℝ := inner u x
  let y := x - c • u
  have hc : |c| ≤ ‖x‖ := by
    have hb : ‖(inner u x : ℝ)‖ ≤ ‖u‖*‖x‖ := norm_inner_le_norm u x
    simpa only [c,Real.norm_eq_abs,hu,one_mul] using hb
  have hone : (inner u u : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq,hu]; norm_num
  have hy : (inner u y : ℝ) = 0 := by
    simp only [y,inner_sub_right,real_inner_smul_right,hone,c,mul_one,sub_self]
  have hyx : ‖y‖ ≤ ‖x‖ := by
    have hh : ‖y‖^2 = ‖x‖^2-c^2 := by
      rw [← real_inner_self_eq_norm_sq]
      have hcx : (inner x u : ℝ) = c := real_inner_comm u x
      simp only [y,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
        hone,hcx,real_inner_self_eq_norm_sq,norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs]
      change _ = ‖x‖^2-c^2
      ring
    nlinarith [norm_nonneg y,norm_nonneg x,sq_nonneg c]
  have hyA : ‖A y‖ ≤ β*‖y‖ := by
    by_cases h0 : y = 0
    · simp [h0]
    let v := ‖y‖⁻¹ • y
    have hy0 : 0 < ‖y‖ := norm_pos_iff.mpr h0
    have hv : ‖v‖ = 1 := by
      rw [show ‖v‖ = ‖‖y‖⁻¹ • y‖ by rfl, norm_smul,Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hy0),inv_mul_cancel₀ hy0.ne']
    have huv : (inner u v : ℝ) = 0 := by simp only [v,real_inner_smul_right,hy,mul_zero]
    have hh := horth v hv huv
    rw [show A v = ‖y‖⁻¹ • A y from A.map_smul _ _,
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hy0),← div_eq_inv_mul] at hh
    exact (div_le_iff₀ hy0).mp hh
  have he : (A - averageProjection u) x = A y + c • (A u-u) := by
    simp only [ContinuousLinearMap.sub_apply,averageProjection_apply,y, map_sub,map_smul,smul_sub]
    change _ = A x - c • A u + (c • A u-c • u)
    abel
  rw [he]
  calc
    _ ≤ ‖A y‖ + ‖c • (A u-u)‖ := norm_add_le _ _
    _ ≤ β*‖x‖ + ‖x‖*η := by
      apply add_le_add (hyA.trans (mul_le_mul_of_nonneg_left hyx hβ))
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul hc hApprox (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring


omit [DecidableEq R] in
theorem power_drift (A : EucOp R) (u : EuclideanSpace ℝ R)
    {H η : ℝ} (hH : 0 ≤ H)
    (hA : ‖A‖ ≤ H) (hApprox : ‖A u-u‖ ≤ η) (m : ℕ) :
    ‖(A^m) u-u‖ ≤ η * (∑ i ∈ Finset.range m, H^i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have he : ((A^(m+1)) u-u) = A ((A^m) u-u) + (A u-u) := by
      rw [pow_succ', ContinuousLinearMap.mul_apply, map_sub]
      abel
    rw [he]
    calc
      _ ≤ ‖A ((A^m) u-u)‖ + ‖A u-u‖ := norm_add_le _ _
      _ ≤ H*(η*(∑ i ∈ Finset.range m,H^i)) + η := by
        apply add_le_add _ hApprox
        exact (A.le_opNorm _).trans (mul_le_mul hA ih (norm_nonneg _) hH)
      _ = _ := by
        rw [Finset.sum_range_succ']
        simp_rw [pow_succ']
        rw [← Finset.mul_sum]
        ring

theorem centered_norm_of_trace_drift (A : EucOp R) (hA : cavitySymmetric A)
    (u : EuclideanSpace ℝ R) (hu : ‖u‖ = 1) (j : ℕ) {H η β : ℝ}
    (hH : 0 ≤ H) (hη : 0 ≤ η) (hβ : 0 ≤ β)
    (hNorm : ‖A‖ ≤ H) (hApprox : ‖A u-u‖ ≤ η)
    (hTrace : cavityTrace (A^(2^(j+1))) ≤
      (max 0 (1 - η*(∑ i ∈ Finset.range (2^j),H^i)))^2 + β^(2^(j+1))) :
    ‖A - averageProjection u‖ ≤ η + β := by
  apply centered_norm_of_trace A hA u hu j hη hβ (le_max_left _ _) hApprox _ hTrace
  apply max_le (norm_nonneg _)
  have h := norm_le_insert' u ((A^(2^j)) u)
  have hDrift := power_drift A u hH hNorm hApprox (2^j)
  rw [hu, norm_sub_rev] at h
  linarith

end Finite

end JSP960.BookPrivateCavity

