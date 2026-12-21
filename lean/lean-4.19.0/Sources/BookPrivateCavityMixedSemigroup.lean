module

public import BookPrivateCavityStarSemigroup
@[expose] public section

namespace JSP960.BookPrivateCavity
open NormedSpace MeasureTheory Set
open JSP960.BookJointSurvival
open scoped BigOperators

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

noncomputable def starVolterra (a r : A) (f : ℝ → A) (t : ℝ) : A :=
  ∫ s in (0:ℝ)..t, exp ((t-s) • a) * r * f s

theorem starVolterra_continuous (a r : A) (f : ℝ → A) (hf : Continuous f) :
    Continuous (starVolterra a r f) := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ _
  let g (t u : ℝ) := exp ((t-t*u) • a) * r * f (t*u)
  have hgc : Continuous (Function.uncurry g) := by
    unfold Function.uncurry g
    exact ((exp_continuous.comp (by fun_prop)).mul continuous_const).mul
      (hf.comp (continuous_fst.mul continuous_snd))
  have h := continuous_parametric_integral_of_continuous (μ := volume) hgc (isCompact_Icc (a := (0:ℝ)) (b := 1))
  convert continuous_id.smul h using 1
  ext t
  change starVolterra a r f t = t • (∫ u in Icc (0:ℝ) 1, g t u)
  have hj := intervalIntegral.smul_integral_comp_mul_left
    (f := fun s => exp ((t-s) • a) * r * f s) (a := 0) (b := 1) t
  simp only [mul_zero, mul_one] at hj
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact hj.symm

theorem starVolterra_add (a r : A) {f g : ℝ → A} (hf : Continuous f) (hg : Continuous g)
    (t : ℝ) : starVolterra a r (fun x => f x + g x) t =
      starVolterra a r f t + starVolterra a r g t := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ _
  have hc : Continuous (fun s : ℝ => exp ((t-s) • a) * r) :=
    (exp_continuous.comp (by fun_prop)).mul continuous_const
  simp only [starVolterra, mul_add]
  exact intervalIntegral.integral_add ((hc.mul hf).intervalIntegrable _ _) ((hc.mul hg).intervalIntegrable _ _)

omit [CompleteSpace A] in
theorem starVolterra_norm (a r : A) {P C S : ℝ} (hP : 0 ≤ P) (hC : 0 ≤ C)
    (hE : ∀ t ∈ Icc 0 S, ‖exp (t • a)‖ ≤ P)
    (f : ℝ → A) (hf : ∀ s ∈ Icc 0 S, ‖f s‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 S) : ‖starVolterra a r f t‖ ≤ S * P * ‖r‖ * C := by
  have h (s : ℝ) (hs : s ∈ uIoc 0 t) : ‖exp ((t-s) • a) * r * f s‖ ≤ P * ‖r‖ * C := by
    have hs' := uIoc_subset_uIcc hs
    rw [uIcc_of_le ht.1] at hs'
    have ht' : t - s ∈ Icc 0 S := ⟨sub_nonneg.mpr hs'.2,
      (sub_le_self _ hs'.1).trans ht.2⟩
    calc
      _ ≤ ‖exp ((t-s) • a) * r‖ * ‖f s‖ := norm_mul_le _ _
      _ ≤ (P * ‖r‖) * C := by
        apply mul_le_mul _ (hf s ⟨hs'.1, hs'.2.trans ht.2⟩) (norm_nonneg _) (by positivity)
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hE _ ht') (norm_nonneg _))
  unfold starVolterra
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const h
  rw [sub_zero, abs_of_nonneg ht.1] at hh
  have hb := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ P * ‖r‖ * C by positivity)
  exact hh.trans (by linarith)


noncomputable def starDyson (a r : A) (f : ℝ → A) : ℕ → ℝ → A
  | 0 => f
  | k+1 => starVolterra a r (starDyson a r f k)

theorem starDyson_continuous (a r : A) (f : ℝ → A) (hf : Continuous f) (k : ℕ) :
    Continuous (starDyson a r f k) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact starVolterra_continuous a r _ ih

theorem starDyson_add (a r : A) {f g : ℝ → A} (hf : Continuous f) (hg : Continuous g)
    (k : ℕ) : starDyson a r (fun x => f x + g x) k =
      fun x => starDyson a r f k x + starDyson a r g k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext t
    simp only [starDyson, ih]
    exact starVolterra_add a r (starDyson_continuous a r f hf k)
      (starDyson_continuous a r g hg k) t

omit [CompleteSpace A] in
theorem starDyson_norm (a r : A) {P C S : ℝ} (hP : 0 ≤ P) (hC : 0 ≤ C)
    (hS : 0 ≤ S) (hE : ∀ t ∈ Icc 0 S, ‖exp (t • a)‖ ≤ P)
    (f : ℝ → A) (hf : ∀ s ∈ Icc 0 S, ‖f s‖ ≤ C) (k : ℕ) :
    ∀ t ∈ Icc 0 S, ‖starDyson a r f k t‖ ≤ (S * P * ‖r‖)^k * C := by
  induction k with
  | zero => simpa [starDyson] using hf
  | succ k ih =>
    intro t ht
    simpa only [starDyson, pow_succ', mul_assoc] using
      starVolterra_norm a r hP (by positivity) hE _ ih ht

omit [CompleteSpace A] in
theorem starDyson_step (a r : A) (f : ℝ → A) (k : ℕ) :
    starDyson a r (starVolterra a r f) k = starDyson a r f (k+1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [starDyson, ih]

theorem starDyson_exact_split (a b : A) (k : ℕ) (t : ℝ) :
    exp (t • b) =
      (∑ j ∈ Finset.range k,
        starDyson a (b-a) (fun s => exp (s • a)) j t) +
      starDyson a (b-a) (fun s => exp (s • b)) k t := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ _
  let f : ℝ → A := fun s => exp (s • b)
  let g : ℝ → A := fun s => exp (s • a)
  have hf : Continuous f := exp_continuous.comp (by fun_prop)
  have hg : Continuous g := exp_continuous.comp (by fun_prop)
  have hD : f = (fun t => g t + starVolterra a (b-a) f t) := funext (op_duhamel_identity a b)
  have ht (k : ℕ) : starDyson a (b-a) f k t =
      starDyson a (b-a) g k t + starDyson a (b-a) f (k+1) t := by
    have h := congrFun (congrArg (fun u => starDyson a (b-a) u k) hD) t

    rw [starDyson_add a (b-a) hg (starVolterra_continuous a (b-a) f hf),starDyson_step] at h
    exact h
  change f t = _
  induction k with
  | zero => simp [starDyson,f]
  | succ k ih =>
    rw [ih,Finset.sum_range_succ, add_assoc]
    exact congrArg (_ + ·) (ht k)


theorem starVolterra_map (φ : A →ₐ[ℝ] B) (hφ : Continuous φ) (a r : A)
    (f : ℝ → A) (hf : Continuous f) (t : ℝ) :
    φ (starVolterra a r f t) = starVolterra (φ a) (φ r) (fun s => φ (f s)) t := by
  let L : A →L[ℝ] B := ⟨φ.toLinearMap,hφ⟩
  let +nondep : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ _
  have hc : Continuous (fun s : ℝ => exp ((t-s) • a) * r * f s) :=
    ((exp_continuous.comp (by fun_prop)).mul continuous_const).mul hf
  change L (starVolterra a r f t) = _
  unfold starVolterra
  rw [← L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro s _
  change φ (exp ((t-s) • a) * r * f s) = _
  rw [map_mul,map_mul,map_exp φ hφ,map_smul]

theorem starDyson_map (φ : A →ₐ[ℝ] B) (hφ : Continuous φ) (a r : A)
    (f : ℝ → A) (hf : Continuous f) (k : ℕ) :
    (fun t => φ (starDyson a r f k t)) =
      starDyson (φ a) (φ r) (fun t => φ (f t)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext t
    simp only [starDyson]
    rw [starVolterra_map φ hφ a r _ (starDyson_continuous a r f hf k), ih]

/-- Mixed-norm finite Dyson bound. The algebra homomorphism reinterprets
the same operator in the Euclidean norm. Only retained terms use the row
norm; the exact finite residual uses the small perturbation norm. -/
theorem mixed_star_semigroup_bound (φ : A →ₐ[ℝ] B) (hφ : Continuous φ)
    (a b : A) {S P κ δ : ℝ} (hS : 0 ≤ S) (hP : 0 ≤ P) (hκ : 0 ≤ κ)
    (hδ : 0 ≤ δ) (hconvert : ∀ x : A, ‖x‖ ≤ κ * ‖φ x‖)
    (hA : ∀ s ∈ Icc 0 S, ‖exp (s • a)‖ ≤ P)
    (hB : ∀ s ∈ Icc 0 S, ‖exp (s • φ a)‖ ≤ 1)
    (hsmall : ‖φ b - φ a‖ ≤ δ) (k : ℕ) :
    ∀ t ∈ Icc 0 S, ‖exp (t • b)‖ ≤
      (∑ j ∈ Finset.range k, (S * P * ‖b-a‖)^j * P) +
        κ * (S * δ)^k * Real.exp (S * δ) := by
  intro t ht
  let +nondep : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ _
  let f : ℝ → A := fun s => exp (s • b)
  have hf : Continuous f := exp_continuous.comp (by fun_prop)
  have hEB : ∀ s ∈ Icc 0 S, ‖exp (s • φ b)‖ ≤ Real.exp (S * δ) := by
    simpa using op_duhamel_semigroup_bound (φ a) (φ b) zero_le_one hδ hsmall hB
  have hr : ‖starDyson a (b-a) f k t‖ ≤ κ * (S * δ)^k * Real.exp (S * δ) := by
    apply (hconvert _).trans
    rw [show φ (starDyson a (b-a) f k t) =
        starDyson (φ a) (φ b - φ a) (fun s => exp (s • φ b)) k t by
      have h := congrFun (starDyson_map φ hφ a (b-a) f hf k) t
      simpa only [map_sub,f,map_exp φ hφ,map_smul] using h]
    have h := starDyson_norm (φ a) (φ b - φ a) zero_le_one (Real.exp_pos _).le
      hS hB _ hEB k t ht
    have hpow : (S * 1 * ‖φ b - φ a‖)^k ≤ (S * δ)^k := by
      rw [mul_one]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hsmall hS) _
    calc
      _ ≤ κ * ((S * 1 * ‖φ b - φ a‖)^k * Real.exp (S * δ)) :=
        mul_le_mul_of_nonneg_left h hκ
      _ ≤ _ := by
        simpa only [mul_one,one_mul,mul_assoc] using mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow (Real.exp_pos (S*δ)).le) hκ
  rw [starDyson_exact_split a b k t]
  refine (norm_add_le _ _).trans ?_
  apply add_le_add _ hr
  refine (norm_sum_le _ _).trans ?_
  exact Finset.sum_le_sum (fun j _ => starDyson_norm a (b-a) hP hP hS hA _ hA j t ht)

end JSP960.BookPrivateCavity

