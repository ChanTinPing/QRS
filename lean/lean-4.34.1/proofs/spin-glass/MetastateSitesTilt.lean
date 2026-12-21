module

public import MetastateSitesCore
@[expose] public section

namespace FVGibbs.Metastate.Sites
open MeasureTheory ProbabilityTheory Filter FVExterior BoundaryGap Real SpinReweight
open InfiniteExterior (Ω)
open scoped Topology ENNReal
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {β σ : ℝ} {j : Selection}
    {u : ℕ → ℕ} {ρ : JointLaw}

/-!
# Limits and exact zeroes under remote bond tilts

The single-bond response formula is uniform in the second moment
appearing in the numerator. If both remote coefficients vanish, then
all word moments of the tilted state converge back to the original.
But for each fixed pair of bonds, four exact zeroes still force the
mixed coefficient to be zero.
-/

private theorem decay (hσ : 1/2 < σ) (hv : 0 < ∫ x, x^2 ∂ν)
    (key : ℕ → Key) {d : ℕ} (hd : 0 < d) :
    ∀ᵐ ω ∂μ ν, Tendsto (fun k : ℕ => ((d+k:ℕ):ℝ)^(-σ) * ω (key k)) atTop (𝓝 0) := by
  let a := fun k : ℕ => ((d+k:ℕ):ℝ)^(-σ)
  let f := fun k : ℕ => fun ω : Ω => ENNReal.ofReal ((a k * ω (key k))^2)
  have he (k : ℕ) : MeasurePreserving (fun ω : Ω => ω (key k)) (μ ν) ν :=
    ⟨measurable_pi_apply _, Measure.infinitePi_map_eval (fun _ : Key => ν) _⟩
  have hm (k : ℕ) : Measurable (f k) := by unfold f; fun_prop
  have hi : Integrable (fun x : ℝ => x^2) ν := by
    by_contra h
    exact hv.ne' (integral_undef h)
  have hu (k : ℕ) : (∫⁻ ω, f k ω ∂μ ν) = ENNReal.ofReal ((a k)^2 * ∫ x, x^2 ∂ν) := by
    simp only [f,mul_pow]
    rw [(he k).lintegral_comp (f := fun x => ENNReal.ofReal (a k ^ 2 * x ^ 2))
      (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
        (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)), integral_const_mul]
  have hs : (∫⁻ ω, ∑' k, f k ω ∂μ ν) ≠ ∞ := by
    rw [lintegral_tsum (fun k => (hm k).aemeasurable)]
    simp only [hu]
    exact ((ChainExterior.side_sum hσ hd).mul_right _).tsum_ofReal_ne_top
  filter_upwards [ae_lt_top (by fun_prop) hs] with ω hω
  have h := (ENNReal.summable_toReal hω.ne).tendsto_atTop_zero.sqrt
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  simpa only [Function.comp_def,f,a,ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_zero] using h

theorem shift_zero (hs : 1/2 < σ) (hv : 0 < ∫ x, x^2 ∂ν)
    (β : ℝ) (a b : ℤ) (hab : a < b) :
    let e := fun n : ℕ => (a,b+(n:ℤ))
    ∀ᵐ ω ∂μ ν, Tendsto (fun n => β * (((e n).2 - (e n).1).toNat:ℝ)^(-σ) * ω (e n))
      atTop (𝓝 0) := by
  intro e
  filter_upwards [decay hs hv e (show 0 < (b-a).toNat by omega)] with ω hω
  have ht := hω.const_mul β
  rw [mul_zero] at ht
  refine ht.congr fun n => ?_
  rw [show ((e n).2 - (e n).1).toNat = (b-a).toNat+n by dsimp [e]; omega,mul_assoc]

theorem move_zero (hs : 1/2 < σ) (hv : 0 < ∫ x, x^2 ∂ν) (hf : (ρ : Measure (Ω × State)).fst = μ ν)
    (β : ℝ) (a b : ℤ) (hab : a < b) :
    let e := fun n : ℕ => (a,b+(n:ℤ))
    ∀ᵐ z ∂draws ρ ν, Tendsto (fun n => BoundaryTail.shift β σ z.1.1 (e n) (z.2 (e n)))
      atTop (𝓝 0) := by
  intro e
  have h : MeasurePreserving (@Prod.fst Ω State) (ρ : Measure (Ω × State)) (μ ν) :=
    ⟨measurable_fst,hf⟩
  have h₁ : MeasurePreserving (fun z : Trial => z.1.1) (draws ρ ν) (μ ν) :=
    h.comp measurePreserving_fst
  have h₂ : MeasurePreserving (@Prod.snd (Ω × State) Ω) (draws ρ ν) (μ ν) :=
    measurePreserving_snd
  have hz := shift_zero hs hv β a b hab
  filter_upwards [h₁.quasiMeasurePreserving.ae hz,h₂.quasiMeasurePreserving.ae hz] with z hz₁ hz₂
  have ht := hz₂.sub hz₁
  rw [sub_zero] at ht
  refine ht.congr fun n => ?_
  rw [BoundaryTail.shift, ite_eq_left (show (e n).1 < (e n).2 by dsimp [e]; omega), mul_sub]

private theorem vanish_prod {x y : ℕ → ℝ} (hx : Tendsto x atTop (𝓝 0)) (hy : ∀ n, |y n| ≤ 1) :
    Tendsto (fun n => x n * y n) atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have ht := hx.abs
  rw [abs_zero] at ht
  refine squeeze_zero (fun _ => abs_nonneg _) (fun n => ?_) ht
  rw [Function.comp_apply,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hy n)

theorem tilt_limit {ω s : Ω} {e : ℕ → Key} {q : ℕ → State} {p : State}
    (hs : Tendsto (fun n => BoundaryTail.shift β σ ω (e n) (s (e n))) atTop (𝓝 0))
    (hq : Tendsto q atTop (𝓝 p)) :
    Tendsto (fun n => T β σ {e n} ω s (q n)) atTop (𝓝 p) := by
  let r n := BoundaryTail.shift β σ ω (e n) (s (e n))
  have ha : Tendsto (fun n => A (r n)) atTop (𝓝 1) := by
    have hh : Continuous A := by unfold A; fun_prop
    simpa [Function.comp_def,r,A] using (hh.tendsto 0).comp hs
  have hb : Tendsto (fun n => B (r n)) atTop (𝓝 0) := by
    have hh : Continuous B := by unfold B; fun_prop
    simpa [Function.comp_def,r,B] using (hh.tendsto 0).comp hs
  refine tendsto_iff_code.mpr fun w => ?_
  have h₁ := vanish_prod (y := fun n => code (q n) ((e n).1 :: (e n).2 :: w))
    hb (fun _ => code_bound _ _)
  have h₂ := vanish_prod (y := fun n => code (q n) [(e n).1,(e n).2])
    hb (fun _ => code_bound _ _)
  have ht := ((ha.mul (tendsto_code hq w)).add h₁).div (ha.add h₂) (by norm_num)
  simp only [code_singleton]
  simp only [one_mul,add_zero,div_one] at ht
  exact ht

private theorem nonzero_B (hb : 0 < β) (σ : ℝ) (ω : Ω) {i : Key} (hi : i.1 < i.2)
    {a : ℝ} (ha : ω i ≠ a) : B (BoundaryTail.shift β σ ω i a) ≠ 0 := by
  intro hz
  unfold B at hz
  have he := Real.exp_injective (show exp (BoundaryTail.shift β σ ω i a) =
      exp (-BoundaryTail.shift β σ ω i a) by linarith)
  have h₀ : BoundaryTail.shift β σ ω i a = 0 := by linarith
  rw [BoundaryTail.shift, ite_eq_left hi] at h₀
  have hd : 0 < (i.2-i.1).toNat := by omega
  exact (mul_ne_zero (by positivity) (sub_ne_zero.mpr ha.symm)) h₀

private theorem edge_zero {ω s : Ω} {p : State} {w : List ℤ} {e : Key}
    (hb : 0 < β) (he : e.1 < e.2) (ha : ω e ≠ s e)
    (h : code p w = 0) (h' : code (T β σ {e} ω s p) w = 0) :
    code p (e.1 :: e.2 :: w) = 0 := by
  rw [code_singleton, h, mul_zero, zero_add, div_eq_zero_iff] at h'
  exact (mul_eq_zero.mp (h'.resolve_right (denominator _ _ _).ne')).resolve_left
    (nonzero_B hb σ ω he ha)

theorem pair_zero {ω s : Ω} {p : State} {w : List ℤ} {a b r : ℤ}
    (hb : 0 < β) (hab : a ≠ b) (ha : a < r) (hc : b < r)
    (he : ω (a,r) ≠ s (a,r)) (hf : ω (b,r) ≠ s (b,r))
    (h : code p w = 0)
    (h₁ : code (T β σ {(a,r)} ω s p) w = 0)
    (h₂ : code (T β σ {(b,r)} ω s p) w = 0)
    (h₃ : code (T β σ {(a,r),(b,r)} ω s p) w = 0) :
    code p (a :: b :: w) = 0 := by
  rw [T_insert β σ {(b,r)} ω s (e := (a,r)) (by simp [hab])] at h₃
  have h₄ := edge_zero hb ha he h h₁
  have h₅ := edge_zero hb ha he h₂ h₃
  have h₆ := edge_zero hb hc hf h₄ h₅
  have hword (x : Config) :
      FVGibbs.word x (b :: r :: a :: r :: w) = FVGibbs.word x (a :: b :: w) := by
    change spin x b * (spin x r * (spin x a * (spin x r * FVGibbs.word x w))) =
      spin x a * (spin x b * FVGibbs.word x w)
    unfold spin
    split_ifs <;> ring
  change code p (b :: r :: a :: r :: w) = 0 at h₆
  simpa only [code,hword] using h₆

end
end FVGibbs.Metastate.Sites
