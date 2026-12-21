module

public import ERReverseMetric
public import Response.ERLower.ReverseTest
@[expose] public section

/-! A determinant estimate for arbitrary conditional scalar laws on
the unit interval. The ratio is anchored at the forward conditional
mean, so tiny probabilities of particular letters need no lower bound. -/
noncomputable section
namespace Response.ERLower.WordKernel
open MeasureTheory Finset Response.ER Response.ER.Profile Response.ER.Probe
open scoped Classical

variable {k : ℕ} (hk : 2 ≤ k) (P Q : ER.Law) (j : Option (Fin k))

def tilted (x y : UnitInterval) := (theta hk y).w j * Reverse.inv k x.val y.val
def rate (x : UnitInterval) := ∫ y, tilted hk j x y ∂P.toMeasure

theorem tilted_cont : Continuous (fun z : UnitInterval × UnitInterval => tilted hk j z.1 z.2) := by
  apply Continuous.mul ((theta_cont hk j).comp continuous_snd)
  have h : Continuous (fun z : UnitInterval × UnitInterval => ER.q k z.1 z.2) := by
    unfold ER.q
    fun_prop
  exact h.inv₀ (fun z => (q_pos hk z.1 z.2).ne')

theorem tilted_row_cont (x : UnitInterval) : Continuous (tilted hk j x) := by
  have h : Continuous (fun y : UnitInterval => ER.q k x y) := by
    unfold ER.q
    fun_prop
  exact (theta_cont hk j).mul (h.inv₀ (fun y => (q_pos hk x y).ne'))

theorem tilted_integrable (x : UnitInterval) : Integrable (tilted hk j x) P.toMeasure := by
  have cf : Continuous (tilted hk j x) := tilted_row_cont hk j x
  exact cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem rate_cont : Continuous (rate hk P j) := by
  unfold rate
  simpa using continuous_parametric_integral_of_continuous
    (μ:=P.toMeasure) (f:=tilted hk j) (tilted_cont hk j) isCompact_univ

theorem theta_le_tilted (x y : UnitInterval) : (theta hk y).w j ≤ tilted hk j x y :=
  le_mul_of_one_le_right ((theta hk y).nonneg _) (Reverse.bound hk x.property y.property).1

theorem rate_nonneg (x : UnitInterval) : 0 ≤ rate hk P j x :=
  integral_nonneg fun y => ((theta hk y).nonneg j).trans (theta_le_tilted hk j x y)

theorem rate_twice (x t : UnitInterval) : rate hk P j x ≤ 2 * rate hk P j t := by
  rw [rate,rate,← integral_const_mul]
  refine integral_mono (tilted_integrable hk P j x) ((tilted_integrable hk P j t).const_mul _) ?_
  intro y
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (theta_le_tilted hk j t y) (by norm_num))
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (Reverse.bound hk x.property y.property).2
    ((theta hk y).nonneg j)

theorem det_row (x t z : UnitInterval) :
    |(rate hk P j x - rate hk Q j x)*Reverse.inv k t.val z.val -
      (rate hk P j t - rate hk Q j t)*Reverse.inv k x.val z.val| ≤
      88 * |x.val-t.val| * distortion P Q := by
  let f (y : UnitInterval) := tilted hk j x y * Reverse.inv k t.val z.val -
    tilted hk j t y * Reverse.inv k x.val z.val
  have cf : Continuous f := by
    have h (u : UnitInterval) : Continuous (tilted hk j u) :=
      tilted_row_cont hk j u
    exact ((h x).mul continuous_const).sub ((h t).mul continuous_const)
  have w := colourWeight_unit (by omega : 1 ≤ k) j
  have bd (y) (hy : y ∈ Set.Icc (0:ℝ) 1) : |colourWeight j y| ≤ 1 :=
    (abs_of_nonneg (w.unit y hy).1).le.trans (w.unit y hy).2
  have eq (y : UnitInterval) : f y =
      colourWeight j y.val * Reverse.det k x.val t.val y.val z.val := by
    have hz : (theta hk y).w j = colourWeight j y.val := by
      cases j
      · exact theta_blank hk y
      · rfl
    simp only [f,tilted,hz,Reverse.det]
    ring
  have hl : LipTest f (88 * |x.val-t.val|) := by
    intro y v
    rw [eq,eq]
    exact Reverse.weighted bd w.change hk x.property t.property y.property z.property v.property
  have read (T : ER.Law) : (∫ y, f y ∂T.toMeasure) =
      rate hk T j x * Reverse.inv k t.val z.val - rate hk T j t * Reverse.inv k x.val z.val := by
    unfold f
    rw [integral_sub ((tilted_integrable hk T j x).mul_const _)
      ((tilted_integrable hk T j t).mul_const _),integral_mul_const,integral_mul_const]
    rfl
  have h := (distortion_gap P Q).2 f _ (by positivity) cf hl
  rw [read,read] at h
  convert h using 2
  ring

theorem det_rate (x t : UnitInterval) :
    |rate hk P j x * rate hk Q j t - rate hk P j t * rate hk Q j x| ≤
      88 * |x.val-t.val| * distortion P Q * rate hk Q j t := by
  let a := rate hk P j x - rate hk Q j x
  let b := rate hk P j t - rate hk Q j t
  let c := 88 * |x.val-t.val| * distortion P Q
  have hc : 0 ≤ c := mul_nonneg (by positivity) (distortion_gap P Q).1
  let f (z) := a * tilted hk j t z - b * tilted hk j x z
  have step (z) : |f z| ≤ c * tilted hk j t z := by
    have q := (theta hk z).nonneg j
    have eq : f z = (a * Reverse.inv k t.val z.val - b * Reverse.inv k x.val z.val) *
        (theta hk z).w j := by unfold f tilted; ring
    rw [eq,abs_mul,abs_of_nonneg q]
    exact mul_le_mul (det_row hk P Q j x t z) (theta_le_tilted hk j t z) q hc
  have left := (tilted_integrable hk Q j t).const_mul a
  have right := (tilted_integrable hk Q j x).const_mul b
  have h : |∫ z, f z ∂Q.toMeasure| ≤ ∫ z, c * tilted hk j t z ∂Q.toMeasure :=
    abs_integral_le_integral_abs.trans
      (integral_mono (left.sub right).abs ((tilted_integrable hk Q j t).const_mul c) step)
  unfold f at h
  rw [integral_sub left right,integral_const_mul,integral_const_mul,integral_const_mul] at h
  change |a * rate hk Q j t - b * rate hk Q j x| ≤ c * rate hk Q j t at h
  refine le_trans (le_of_eq ?_) h
  unfold a b
  congr 1
  ring

theorem tilt_anchor (x t : UnitInterval) (pos : 0 < rate hk Q j t) :
    |rate hk P j x - (rate hk P j t / rate hk Q j t) * rate hk Q j x| ≤
      88 * |x.val-t.val| * distortion P Q := by
  rw [div_mul_eq_mul_div,← mul_div_cancel_right₀ (rate hk P j x) pos.ne',← sub_div,
    abs_div,abs_of_pos pos,div_le_iff₀ pos]
  exact det_rate hk P Q j x t

#print axioms tilt_anchor
end Response.ERLower.WordKernel
