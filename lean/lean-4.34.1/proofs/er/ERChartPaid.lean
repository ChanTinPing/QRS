module

public import ERChartGrid
@[expose] public section

/-! The tilted read is continuous even at a zero-weight observation.
The reciprocal prior is bounded geometrically in the number of inputs. -/
noncomputable section
namespace Response.ERLower.Chart
open MeasureTheory Finset Filter Response.ER QRSColour Response.ER.Probe
open scoped Classical Topology

variable {k n : ℕ} {d : ℝ} (hk : 2 ≤ k)

theorem out_cont_at (y : Fin n → T k) (h : Channel.Z (oldWord (col k).letter y) ≠ 0) :
    ContinuousAt (out hk n) y := by
  refine ContinuousAt.prodMk ((continuous_message hk n).comp scalars_cont).continuousAt ?_
  apply tendsto_subtype_rng.mpr
  apply tendsto_pi_nhds.mpr
  intro a
  have raw : Continuous (fun z : Fin n → T k =>
      rawLetter (oldWord (col k).letter z) (some a)) :=
    continuous_channel_word (fun i (x : Fin n → T k) => (col k).letter (x i))
      (fun i b => ((col k).P b).continuous.comp (continuous_apply i))
      (fun _ => readLetter (some a)) (fun _ => continuous_const)
  exact (raw.continuousAt.div (continuous_family_wordZ (col k) n).continuousAt h).tendsto

theorem ratio_bound (y : Fin n → T k) : ratio hk y ≤ (2:ℝ)^n := by
  let a : Fin k := ⟨0,by omega⟩
  have h := fixed_colour_floor (1/2) (by norm_num)
    (oldWord (symmetricFamily hk (u k)).letter y) a
    (fun p hp => by
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp hp
      exact hi ▸ symmetric_half_floor hk (u k) a (y i))
  simp only [oldWord,List.length_ofFn] at h
  apply (div_le_iff₀ (continuous_family_prior_positive hk (u k) y)).mpr
  refine (channel_z_mem _).2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity)))
  rw [← mul_pow]
  norm_num

def paid (n : ℕ) (f : C(T k,ℝ)) : C(Fin n → T k,ℝ) where
  toFun y := ratio hk y * f (out hk n y)
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases h : Channel.Z (oldWord (col k).letter y) = 0
    · have hz : ratio hk y = 0 := by rw [ratio_eq,h,zero_div]
      change Tendsto _ _ (𝓝 (ratio hk y * f (out hk n y)))
      rw [hz,zero_mul]
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero (fun _ => norm_nonneg _) (g:=fun z => ratio hk z * ‖f‖) ?_ ?_
      · intro z
        rw [norm_mul,Real.norm_eq_abs (ratio hk z),abs_of_nonneg (ratio_nonneg hk z)]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (ratio_nonneg hk _)
      simpa only [hz,zero_mul] using ((ratio_cont hk n).continuousAt (x:=y)).tendsto.mul_const ‖f‖
    exact (ratio_cont hk n).continuousAt.mul (f.continuous.continuousAt.comp (out_cont_at hk y h))

def updateRead (d : ℝ) (f : C(T k,ℝ)) (μ : ProbabilityMeasure (T k)) :=
  ∑' n, poissonMass d n * (∫ y, paid hk n f y ∂iid μ n)

theorem updateRead_cont (hd : 0 < d) (f : C(T k,ℝ)) : Continuous (updateRead hk d f) := by
  have S : Summable (fun n => poissonMass d n * ((2:ℝ)^n * ‖f‖)) := by
    simpa only [mul_assoc] using ((poisson_pgf d 2).summable.mul_right ‖f‖)
  refine continuous_tsum (fun n => continuous_const.mul ?_) S ?_
  · have h : Continuous (fun μ : ProbabilityMeasure (T k) => ProbabilityMeasure.pi
        (α := fun _ : Fin n => T k) (fun _ => μ)) :=
      ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ => continuous_id)
    exact (read_cont (paid hk n f).continuous).comp h
  intro n μ
  rw [norm_mul,Real.norm_eq_abs (poissonMass d n),abs_of_nonneg (mass_nonneg hd.le n)]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg hd.le n)
  have bd (y : Fin n → T k) : ‖paid hk n f y‖ ≤ 2^n * ‖f‖ := by
    change ‖ratio hk y * f (out hk n y)‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs (ratio hk y),abs_of_nonneg (ratio_nonneg hk y)]
    exact mul_le_mul (ratio_bound hk y) (f.norm_coe_le_norm _) (norm_nonneg _) (by positivity)
  simpa using
    norm_integral_le_of_norm_le_const (μ:=iid μ n) (Eventually.of_forall bd)

#print axioms updateRead_cont
end Response.ERLower.Chart
