module

public import Response.SATModel.Letter
@[expose] public section
open MeasureTheory Real Finset Finsupp
noncomputable section
namespace Response.SATModel.Field.Mobius
open ER (Law UnitInterval)
open scoped RealInnerProductSpace

variable {c p q : ℝ}

/-- The centered logarithmic Gram geometry on the full real disc. -/
def ray (x : ℝ) (hx : |x| < 1) : Space :=
  ⟨fun n => x^(n+1) / √((n:ℝ)+1), by
    apply memℓp_gen
    have ht : |x^2| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg x) hx (by decide)
    refine (hasSum_pow_div_log_of_abs_lt_one ht).summable.congr (fun n => ?_)
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,
      sq_abs,div_pow,Real.sq_sqrt (show (0:ℝ) ≤ n+1 by positivity)]
    rw [← pow_mul,Nat.mul_comm,pow_mul]⟩

@[simp] theorem ray_coord (x : ℝ) (hx : |x| < 1) (n : ℕ) :
    coord (ray x hx) n = x^(n+1) :=
  div_mul_cancel₀ _ (Real.sqrt_pos.mpr (show (0:ℝ) < n+1 by positivity)).ne'

theorem inside (hp : |p| < 1) (hq : |q| < 1) : |p*q| < 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hq.le).trans_lt hp

theorem pos (hp : |p| < 1) (hq : |q| < 1) : 0 < 1 - p*q :=
  sub_pos.mpr ((le_abs_self _).trans_lt (inside hp hq))

theorem ray_inner (hp : |p| < 1) (hq : |q| < 1) :
    ⟪ray p hp,ray q hq⟫ = -log (1-p*q) := by
  apply (coord_inner _ _).unique
  simpa only [ray_coord,mul_pow] using hasSum_pow_div_log_of_abs_lt_one (inside hp hq)

def flip (c p : ℝ) := (c-p)/(1-c*p)

theorem affine (hc : |c| < 1) (hp : |p| < 1) :
    1-flip c p*c = (1-c*c)/(1-c*p) := by
  have := pos hc hp
  unfold flip
  field_simp
  ring

theorem joint (hc : |c| < 1) (hp : |p| < 1) (hq : |q| < 1) :
    1-flip c p*flip c q = (1-c*c)*(1-p*q)/((1-c*p)*(1-c*q)) := by
  have := pos hc hp
  have := pos hc hq
  unfold flip
  field_simp
  ring

theorem flip_in (hc : |c| < 1) (hp : |p| < 1) : |flip c p| < 1 := by
  have h := joint hc hp hp
  have hh := div_pos (mul_pos (pos hc hc) (pos hp hp)) (mul_pos (pos hc hp) (pos hc hp))
  rw [←h] at hh
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [sq_abs]; linarith)

theorem centered (hc : |c| < 1) (hp : |p| < 1) (hq : |q| < 1) :
    ⟪ray (flip c p) (flip_in hc hp) - ray c hc,
      ray (flip c q) (flip_in hc hq) - ray c hc⟫ = -log (1-p*q) := by
  simp only [inner_sub_left,inner_sub_right,ray_inner,joint hc hp hq,affine hc hp,
    mul_comm c (flip c q),affine hc hq]
  rw [log_div (mul_pos (pos hc hc) (pos hp hq)).ne' (mul_pos (pos hc hp) (pos hc hq)).ne',
    log_mul (pos hc hc).ne' (pos hp hq).ne',log_mul (pos hc hp).ne' (pos hc hq).ne',
    log_div (pos hc hc).ne' (pos hc hp).ne',log_div (pos hc hc).ne' (pos hc hq).ne']
  ring

theorem probe_in (p : Probe) : |1-p.val.val| < 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr p.val.property.2)]
  exact sub_lt_self _ p.property

def turned (c : ℝ) (hc : |c| < 1) (p : Probe) :=
  ray _ (flip_in hc (probe_in p)) - ray c hc

theorem packet (hc : |c| < 1) (x : Probe →₀ ℝ) :
    ‖Bridge.combine (turned c hc) x‖ = ‖Bridge.combine atom x‖ := by
  have he (p q : Probe) : ⟪turned c hc p,turned c hc q⟫ = hitCost p.val q.val :=
    centered hc (probe_in p) (probe_in q)
  apply le_antisymm <;> apply le_of_sq_le_sq _ (norm_nonneg _) <;>
    simp only [← real_inner_self_eq_norm_sq,Bridge.combine,linearCombination_apply,
      Finsupp.sum,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
      he,atom_inner,le_refl]

theorem rotation (hc : |c| < 1) :
    ∃ T : Space →L[ℝ] Space, ‖T‖ ≤ 1 ∧ ∀ p : Probe, T (atom p) = turned c hc p := by
  have h : ∀ x : Probe →₀ ℝ, ‖Bridge.combine (turned c hc) x‖ ≤ 1 * ‖Bridge.combine atom x‖ :=
    fun x => by rw [packet,one_mul]
  refine ⟨_,LinearMap.opNorm_extendOfNorm_le dense_atoms zero_le_one h,?_⟩
  intro p
  simpa only [Bridge.unit] using
    LinearMap.extendOfNorm_eq dense_atoms ⟨1,h⟩ (single p 1)

theorem isometry (hc : |c| < 1) :
    ∃ T : Space →L[ℝ] Space, (∀ x, ‖T x‖ = ‖x‖) ∧ ∀ p : Probe, T (atom p) = turned c hc p := by
  obtain ⟨T,_,ht⟩ := rotation hc
  refine ⟨T,?_,ht⟩
  intro z
  apply dense_atoms.induction_on z (p := fun x => ‖T x‖ = ‖x‖)
    (isClosed_eq (by fun_prop) continuous_norm)
  intro x
  rw [← packet hc]
  simp only [Bridge.combine,linearCombination_apply,Finsupp.sum,map_sum,map_smul,ht]

def view (c : ℝ) (s : UnitInterval) := flip c (1-s.val)

theorem view_meas (c : ℝ) : Measurable (view c) := by unfold view flip; fun_prop

theorem read (hc : |c| < 1) {T : Space →L[ℝ] Space}
    (ht : ∀ p : Probe, T (atom p) = turned c hc p)
    {P : Law} (hp : Alive P) (i : ℕ) :
    coord (T (spectrum P)) i = (∫ s, view c s ^ (i+1) ∂P.toMeasure) - c^(i+1) := by
  have h := hp.letter
  rw [spectrum,← T.integral_comp_comm h,coord_int (T.integrable_comp h)]
  have hi : Integrable (fun s => view c s ^ (i+1)) P.toMeasure := by
    apply (integrable_const (μ := P.toMeasure) (1:ℝ)).mono'
      ((view_meas c |>.pow_const _).aestronglyMeasurable)
    filter_upwards [hp.1] with s hs
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (flip_in hc (probe_in ⟨s,hs⟩)).le
  rw [← show (∫ _s : UnitInterval, c^(i+1) ∂P.toMeasure) = c^(i+1) by simp,
    ← integral_sub hi (integrable_const _)]
  refine integral_congr_ae ?_
  filter_upwards [hp.1] with s hs
  rw [letter_pos hs,ht,turned,coord_sub,ray_coord,ray_coord]
  rfl

variable {P Q : Law} {u v : ℝ}

theorem powers (hc : |c| < 1) (hp : Alive P) (hq : Alive Q) (i : ℕ) :
    |(∫ s, view c s ^ i ∂P.toMeasure) - (∫ s, view c s ^ i ∂Q.toMeasure)| ≤
      (i:ℝ)*‖spectrum P-spectrum Q‖ := by
  cases i with
  | zero => simp
  | succ n =>
    obtain ⟨T,hT,ht⟩ := rotation hc
    have he : coord (T (spectrum P-spectrum Q)) n =
        (∫ s, view c s ^ (n+1) ∂P.toMeasure) - (∫ s, view c s ^ (n+1) ∂Q.toMeasure) := by
      rw [map_sub,coord_sub,read hc ht hp,read hc ht hq]
      ring
    rw [← he,coord,abs_mul,abs_of_nonneg (sqrt_nonneg _),mul_comm,Nat.cast_succ]
    have hb := lp.norm_apply_le_norm (by norm_num) (T (spectrum P-spectrum Q)) n
    rw [Real.norm_eq_abs] at hb
    refine mul_le_mul ?_ (hb.trans ?_) (abs_nonneg _) (by positivity)
    · exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [(Nat.cast_nonneg (α:=ℝ) n)]⟩
    exact (T.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hT (norm_nonneg _)).trans
      (one_mul _).le)

def test (u v c : ℝ) (s : UnitInterval) := u+v*view c s

theorem test_meas (u v c : ℝ) : Measurable (test u v c) :=
  measurable_const.add (measurable_const.mul (view_meas _))

theorem test_le (hc : |c| < 1) (hv : |u|+|v| ≤ 1) (s : UnitInterval) (hs : 0 < s.val) :
    |test u v c s| ≤ 1 := by
  refine (abs_add_le u _).trans ?_
  rw [abs_mul]
  exact (add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg v)
    (flip_in hc (probe_in ⟨s,hs⟩)).le)).trans hv

theorem joint_int (hc : |c| < 1) (hv : |u|+|v| ≤ 1) (hp : Alive P) (n j : ℕ) :
    Integrable (fun s => test u v c s ^ n * view c s ^ j) P.toMeasure := by
  apply (integrable_const (μ := P.toMeasure) (1:ℝ)).mono'
    (((test_meas _ _ _).pow_const _).mul ((view_meas _).pow_const _)).aestronglyMeasurable
  filter_upwards [hp.1] with s hs
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul,abs_pow,abs_pow]
  exact (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (abs_nonneg _) (flip_in hc (probe_in ⟨s,hs⟩)).le)).trans
    (pow_le_one₀ (abs_nonneg _) (test_le hc hv s hs))

def mixed (P : Law) (u v c : ℝ) (i j : ℕ) :=
  ∫ s, test u v c s ^ i * view c s ^ j ∂P.toMeasure

theorem step (hc : |c| < 1) (hv : |u|+|v| ≤ 1) (hp : Alive P) (n j : ℕ) :
    mixed P u v c (n+1) j = u * mixed P u v c n j + v * mixed P u v c n (j+1) := by
  unfold mixed
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    ((joint_int hc hv hp n j).const_mul u) ((joint_int hc hv hp n (j+1)).const_mul v)]
  refine integral_congr_ae <| Filter.Eventually.of_forall fun s => ?_
  simp only [test,pow_succ]
  ring

theorem mix_near (hc : |c| < 1) (hv : |u|+|v| ≤ 1)
    (hp : Alive P) (hq : Alive Q) (i j : ℕ) :
    |mixed P u v c i j - mixed Q u v c i j| ≤
      ((j:ℝ)+i*|v|)*‖spectrum P-spectrum Q‖ := by
  induction i generalizing j with
  | zero => simpa [mixed] using powers hc hp hq j
  | succ n ih =>
    rw [step hc hv hp,step hc hv hq,add_sub_add_comm,← mul_sub,← mul_sub]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,Nat.cast_succ]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih j) (abs_nonneg u))
      (mul_le_mul_of_nonneg_left (ih (j+1)) (abs_nonneg v))).trans ?_
    rw [Nat.cast_succ]
    have hw := mul_le_mul_of_nonneg_right hv
      (show 0 ≤ ((j:ℝ)+n*|v|)*‖spectrum P-spectrum Q‖ by positivity)
    linarith only [hw]

/-- A single estimate covers both ordered reference probes and the
continuum of moving two-scale probes, without inverse-survival constants. -/
theorem test_near (hc : |c| < 1) (hv : |u|+|v| ≤ 1)
    (hp : Alive P) (hq : Alive Q) (i : ℕ) :
    |(∫ s, test u v c s ^ i ∂P.toMeasure) - (∫ s, test u v c s ^ i ∂Q.toMeasure)| ≤
      i * |v| * ‖spectrum P-spectrum Q‖ := by
  simpa [mixed] using mix_near hc hv hp hq i 0

end Response.SATModel.Field.Mobius
#print axioms Response.SATModel.Field.Mobius.isometry
#print axioms Response.SATModel.Field.Mobius.test_near
