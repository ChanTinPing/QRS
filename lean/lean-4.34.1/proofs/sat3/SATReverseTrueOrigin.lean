module

public import SATReverseOriginMeasure
public import SATReverseStationaryAtom
public import SATReverseMarkedWeight
@[expose] public section

/-! Instantiate the extra inverse-origin correction against the same
two true unassigned arms and independent true sibling as the forward
reciprocal operator. -/
noncomputable section
open scoped Classical ENNReal Topology
open Set MeasureTheory ProbabilityTheory Filter Response.ER
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

theorem trueV_range (p : WholeHalf) : bareRound.V p ∈ Ico 0 1 := by
  have h : bareRound.V p = fieldU (bareRound.D p) (bareRound.A p) := by
    unfold NorthRoundState.V fieldV fieldU
    congr 1
    unfold fieldW
    ring
  rw [h]
  exact physical_fieldU_range (bareRound.armD p) (bareRound.armA p)

theorem true_c_balance (p : WholeHalf) : bareRound.C p = 1-bareRound.U p-bareRound.V p := by
  have hW := (physical_fieldW_pos (bareRound.armA p) (bareRound.armD p)).ne'
  unfold NorthRoundState.C NorthRoundState.U NorthRoundState.V fieldU fieldV fieldC
  field_simp [hW]
  unfold fieldW
  ring

theorem trueV_measurable : Measurable bareRound.V := by
  have hA := bareRound.measA
  have hD := bareRound.measD
  unfold NorthRoundState.V fieldV fieldW
  fun_prop

theorem trueU_inv_pow (n : ℕ) : Integrable (fun p => ((1-bareRound.U p)⁻¹)^n) wholeBareLaw := by
  refine (actual_bare_inverse_gap_pow n).congr ?_
  filter_upwards [bareValid_ae] with p hp
  rw [(bareRound_actual p hp).2.2]
  rfl

def trueOriginEnv : OriginEnvironment (WholeHalf × WholeHalf) where
  law := wholeBareLaw.prod wholeBareLaw
  U p := bareRound.U p.1
  V p := bareRound.V p.1
  C p := bareRound.C p.1
  b p := bareRound.U p.2
  mem := Eventually.of_forall fun p => ⟨⟨(bareRound.U_range p.1).1,(bareRound.U_range p.1).2.le⟩,
    trueV_range p.1,bareRound.U_range p.2,true_c_balance p.1,bareRound.C_pos p.1⟩
  measU := bareRound.measU.comp measurable_fst
  measV := trueV_measurable.comp measurable_fst
  measC := bareRound.measC.comp measurable_fst
  measB := bareRound.measU.comp measurable_snd
  i3 := (trueU_inv_pow 3).comp_snd wholeBareLaw
  i4 := (trueU_inv_pow 4).comp_snd wholeBareLaw

theorem trueOriginEnv_atom_mean :
    (∫ z,trueOriginEnv.atom z ∂trueOriginEnv.law) < (1/100:ℝ) := by
  let Q := trueOriginEnv.law
  let _ : IsProbabilityMeasure Q := show IsProbabilityMeasure (wholeBareLaw.prod wholeBareLaw) from inferInstance
  have hv : ∀ᵐ p : WholeHalf × WholeHalf ∂Q,bareValid p.1 :=
    Measure.quasiMeasurePreserving_fst.ae bareValid_ae
  have hm : Integrable (fun z : WholeHalf × WholeHalf => trueOriginEnv.atom z) Q := by
    have ha : Measurable (fun z => trueOriginEnv.atom z) :=
      Measurable.ite (measurableSet_eq_fun trueOriginEnv.measU measurable_const)
        (trueOriginEnv.measB.mul (measurable_const.sub trueOriginEnv.measV)) measurable_const
    refine (integrable_const 1).mono' ha.aestronglyMeasurable ?_
    filter_upwards [trueOriginEnv.mem] with p ⟨_,hV,hB,_,_⟩
    unfold OriginEnvironment.atom
    split
    · rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hB.1 (sub_nonneg.mpr hV.2.le))]
      exact (mul_le_of_le_one_right hB.1 (sub_le_self 1 hV.1)).trans hB.2.le
    · norm_num
  let g := fun p : WholeHalf => positiveField (p 0)
  have hg : Measurable g := positiveField_measurable.comp (measurable_pi_apply 0)
  have hGi : Integrable g wholeBareLaw := (integrable_const 1).mono' hg.aestronglyMeasurable
    (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs,abs_of_nonneg (positiveField_range (p 0)).1]
      exact (positiveField_range (p 0)).2)
  have h1 : Integrable (fun p : WholeHalf × WholeHalf => 1-g p.1) Q :=
    (integrable_const 1).sub (hGi.comp_fst wholeBareLaw)
  have hn : ∀ᵐ p : WholeHalf × WholeHalf ∂Q, trueOriginEnv.atom p ≤ 1-g p.1 := by
    filter_upwards [hv,trueOriginEnv.mem] with p hU ⟨_,hV,hB,_,_⟩
    have he := (bareRound_actual p.1 hU).2.2
    change (if bareRound.U p.1=0 then bareRound.U p.2*(1-bareRound.V p.1) else 0) ≤
      1-positiveField (p.1 0)
    rw [he]
    by_cases hp : (p.1 0).val=0
    · rw [ite_eq_left hp]
      simp only [positiveField,hp,lt_self_iff_false,ite_false,sub_zero]
      exact (mul_le_of_le_one_right hB.1 (sub_le_self 1 hV.1)).trans hB.2.le
    · have hpos := lt_of_le_of_ne (p.1 0).property.1 (Ne.symm hp)
      simp [hp,positiveField,hpos]
  have he := integral_mono_ae hm h1 hn
  have hg1 : Integrable (fun p : WholeHalf × WholeHalf => g p.1) Q := hGi.comp_fst wholeBareLaw
  rw [integral_sub (integrable_const 1) hg1] at he
  have hh : (∫ p : WholeHalf × WholeHalf,g p.1 ∂Q) = ∫ p : WholeHalf,g p ∂wholeBareLaw := by
    change (∫ p : WholeHalf × WholeHalf,g p.1 ∂wholeBareLaw.prod wholeBareLaw) = _
    rw [integral_fun_fst g]
    simp
  rw [hh,integral_const] at he
  simp only [probReal_univ,smul_eq_mul,one_mul] at he
  have hroot : (∫ p : WholeHalf,g p ∂wholeBareLaw) =
      ∫ x,positiveField x ∂Boundary.prior.toMeasure := by
    have hμ : Measure.map (fun p : WholeHalf => p 0) wholeBareLaw = Boundary.prior.toMeasure :=
      wholeBareLaw_readField 0
    rw [← hμ,integral_map (measurable_pi_apply 0).aemeasurable positiveField_measurable.aestronglyMeasurable]
  rw [hroot] at he
  exact he.trans_lt (by linarith only [true_positive_atom_high])

def trueOriginRate (x : ℝ) : ℝ := 2*Boundary.rate * trueOriginEnv.read x

theorem trueOriginRate_at_zero :
    Tendsto (fun x => x*trueOriginRate x) (𝓝[>] (0:ℝ))
      (𝓝 (2*Boundary.rate*(∫ z,trueOriginEnv.atom z ∂trueOriginEnv.law))) := by
  have h := (trueOriginEnv.read_scaled_limit).const_mul (2*Boundary.rate)
  exact h.congr' (Eventually.of_forall fun x => by unfold trueOriginRate; ring)

theorem trueOriginRate_small_coeff :
    (2*Boundary.rate)*(∫ z,trueOriginEnv.atom z ∂trueOriginEnv.law) < (3/10:ℝ) := by
  have h1 := mul_lt_mul_of_pos_left trueOriginEnv_atom_mean
    (mul_pos (by norm_num : (0:ℝ)<2) Boundary.rate_pos)
  have h2 : 2*Boundary.rate < 24 := by unfold Boundary.rate; linarith [Boundary.density_lt]
  linarith only [h1,h2]

/-- The exact signed-origin part may be joined to any supplied actual
squared contraction coefficient q ≥ 0.3, giving a slightly weaker
rate for the combined endpoint witness. -/
theorem actual_two_end_weight {S : ℝ → ℝ} {q q' : ℝ}
    (hq : (3/10:ℝ)≤q) (hqq : q<q')
    (hS : ∀ x ∈ Ioo (0:ℝ) 1, S x≤q/(1-x)) :
    ∃ η : ℝ,0<η ∧ ∀ x ∈ Ioo (0:ℝ) 1,
      S x+η*trueOriginRate x≤q'*((1-x)⁻¹+η/x) := by
  have hq0 : 0≤q' := (by norm_num : (0:ℝ)≤3/10).trans (hq.trans hqq.le)
  have hl := (tendsto_order.1 trueOriginRate_at_zero).2 q'
    (trueOriginRate_small_coeff.trans (hq.trans_lt hqq))
  obtain ⟨δ,hd,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hl
  let C := (2*Boundary.rate)*δ⁻¹*
    (∫ z, ((1-trueOriginEnv.b z)⁻¹)^3+((1-trueOriginEnv.b z)⁻¹)^4 ∂trueOriginEnv.law)
  have hC : 0≤C := by
    unfold C
    apply mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) Boundary.rate_pos.le) (inv_nonneg.mpr hd.le))
    apply integral_nonneg_of_ae
    filter_upwards [trueOriginEnv.mem] with z ⟨_,_,hb,_,_⟩
    exact add_nonneg (pow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hb.2.le)) _)
      (pow_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hb.2.le)) _)
  apply two_end_weight hqq hq0 hC hS (d:=δ)
  · intro x hx hxd
    have h : x*trueOriginRate x<q' := hsub ⟨hx.1,hxd⟩
    exact (le_div_iff₀ hx.1).mpr (by simpa [mul_comm] using h.le)
  · intro x hx hxd
    have h := mul_le_mul_of_nonneg_left (trueOriginEnv.read_away_bound hd ⟨hx.1,hx.2.le⟩ hxd)
      (mul_nonneg (by norm_num : (0:ℝ)≤2) Boundary.rate_pos.le)
    exact h.trans_eq (by unfold C; ring)

#print axioms trueOriginRate_at_zero
#print axioms actual_two_end_weight
end Response.SATModel.ReverseReport
