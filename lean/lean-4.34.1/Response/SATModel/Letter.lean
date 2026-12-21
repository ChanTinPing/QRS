module

public import Response.SATModel.Sandwich
@[expose] public section

/-!
# Moment vectors under probability laws

The injection of a positive survival into the moment space is continuous.
At survival zero only an arbitrary measurable extension is used; all
integral identities assume this value has zero mass.
-/
noncomputable section
namespace Response.SATModel.Field
open MeasureTheory Real Finset Filter
open ER (Law UnitInterval)
open SATSign (invValue)
open scoped RealInnerProductSpace Topology

def letter (x : UnitInterval) : Space :=
  if h : 0 < x.val then atom ⟨x,h⟩ else 0

theorem letter_pos {x : UnitInterval} (hx : 0 < x.val) :
    letter x = atom ⟨x,hx⟩ := by simp only [letter,dite_eq_left hx]

theorem atom_cont : Continuous atom := by
  have hg (f g : Probe → Probe) (hf : Continuous f) (hh : Continuous g) :
      Continuous (fun s => hitCost (f s).val (g s).val) := by
    unfold hitCost
    apply Continuous.neg
    apply Continuous.log
    · fun_prop
    intro s
    have hb := mul_le_of_le_one_right (sub_nonneg.mpr (f s).val.property.2)
      (sub_le_self _ (g s).val.property.1)
    exact (sub_pos.mpr (hb.trans_lt (sub_lt_self _ (f s).property))).ne'
  refine continuous_iff_continuousAt.mpr fun t => ?_
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have h : Continuous (fun s => ‖atom s - atom t‖^2) := by
    simp_rw [norm_sub_sq_real,← real_inner_self_eq_norm_sq,atom_inner]
    exact ((hg id id continuous_id continuous_id).sub (continuous_const.mul
      (hg id (fun _ => t) continuous_id continuous_const))).add continuous_const
  simpa only [Real.sqrt_sq (norm_nonneg _), sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),Real.sqrt_zero] using
    (h.sqrt.tendsto t)

theorem letter_sm : StronglyMeasurable letter := by
  exact StronglyMeasurable.dite (s := {x : UnitInterval | 0 < x.val})
    atom_cont.stronglyMeasurable stronglyMeasurable_const
      (measurableSet_lt measurable_const measurable_subtypeVal)

theorem letter_norm {x : UnitInterval} (hx : 0 < x.val) :
    ‖letter x‖^2 ≤ invValue x := by
  rw [letter_pos hx,← real_inner_self_eq_norm_sq,atom_inner,hitCost]
  let t := 1 - (1-x.val)*(1-x.val)
  have h : x.val ≤ t := by
    unfold t
    linarith [mul_le_of_le_one_right (sub_nonneg.mpr x.property.2) (sub_le_self _ x.property.1)]
  change -log t ≤ x.val⁻¹
  rw [← log_inv]
  apply (log_le_sub_one_of_pos (inv_pos.mpr (hx.trans_le h))).trans
  exact (sub_le_self _ zero_le_one).trans (by
    simpa only [one_div] using one_div_le_one_div_of_le hx h)

theorem letter_int {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {g : Ω → UnitInterval} (hm : Measurable g) (ha : ∀ᵐ u ∂μ, 0 < (g u).val)
    (hi : Integrable (fun u => invValue (g u)) μ) :
    Integrable (fun u => letter (g u)) μ := by
  apply (hi.add (integrable_const 1)).mono'
    ((letter_sm.comp_measurable hm).aestronglyMeasurable)
  filter_upwards [ha] with u hu
  change ‖letter (g u)‖ ≤ invValue (g u) + 1
  nlinarith [letter_norm hu,sq_nonneg (‖letter (g u)‖ - 1)]

theorem coord_int {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → Space} (hg : Integrable g μ) (n : ℕ) :
    coord (∫ u,g u ∂μ) n = ∫ u,coord (g u) n ∂μ := by
  let L : Space →L[ℝ] ℝ := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n
  change L (∫ u,g u ∂μ) * _ = ∫ u,L (g u) * _ ∂μ
  rw [integral_mul_const,L.integral_comp_comm hg]

theorem inner_int {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → Space} (hg : Integrable g μ) (z : Space) :
    ⟪z,∫ u,g u ∂μ⟫ = ∫ u,⟪z,g u⟫ ∂μ :=
  ((innerSL ℝ z).integral_comp_comm hg).symm

theorem coord_ext {u v : Space} (he : ∀ n, coord u n = coord v n) : u = v := by
  apply lp.ext
  funext n
  exact mul_right_cancel₀ (Real.sqrt_pos.mpr (show (0:ℝ)<n+1 by positivity)).ne' (he n)

@[simp] theorem coord_add (x y : Space) (n : ℕ) :
    coord (x + y) n = coord x n + coord y n := by
  simp only [coord,FunLike.coe_add,Pi.add_apply,add_mul]

@[simp] theorem coord_sub (x y : Space) (n : ℕ) :
    coord (x - y) n = coord x n - coord y n := by
  simp only [coord,FunLike.coe_sub,Pi.sub_apply,sub_mul]

@[simp] theorem coord_smul (x : Space) (r : ℝ) (n : ℕ) :
    coord (r • x) n = r * coord x n := by
  simp only [coord,FunLike.coe_smul,Pi.smul_apply,smul_eq_mul,mul_assoc]

def mirror (s : UnitInterval) : UnitInterval :=
  ⟨1-s.val,sub_nonneg.mpr s.property.2,sub_le_self _ s.property.1⟩

def spectrum (P : Law) := ∫ s, letter s ∂P.toMeasure
def vector (P : Law) := ∫ x, letter (mirror x) ∂P.toMeasure

variable {P : Law}

theorem Alive.letter (hp : Alive P) : Integrable letter P.toMeasure :=
  letter_int measurable_id hp.1 hp.2

theorem vector_int (hp : SAT.Regular P) :
    Integrable (fun x => letter (mirror x)) P.toMeasure :=
  letter_int (by unfold mirror; fun_prop)
    (hp.1.mono (fun _ h => sub_pos.mpr h)) hp.2

theorem spectrum_coord (hp : Alive P) (n : ℕ) :
    coord (spectrum P) n = ∫ s,(1-s.val)^(n+1) ∂P.toMeasure := by
  rw [spectrum,coord_int hp.letter]
  apply integral_congr_ae
  filter_upwards [hp.1] with s hs
  rw [letter_pos hs,coord_atom]

theorem vector_coord (hp : SAT.Regular P) (n : ℕ) :
    coord (vector P) n = moment P (n+1) := by
  rw [vector,coord_int (vector_int hp),moment]
  apply integral_congr_ae
  filter_upwards [hp.1] with s hs
  rw [letter_pos (x := mirror s) (sub_pos.mpr hs),coord_atom]
  simp [mirror]

theorem warning_coord (hp : SAT.Regular P) (n : ℕ) :
    coord (spectrum (warning P)) n = coord (vector P) n ^ 2 := by
  rw [spectrum_coord (alive_warning hp),vector_coord hp]
  have hm : (warning P).toMeasure = (SAT.independent P P).map (Function.uncurry SAT.avoid) := rfl
  have hv : Continuous (fun s : UnitInterval => (1-s.val)^(n+1)) := by fun_prop
  rw [hm,integral_map SAT.avoid_cont.measurable.aemeasurable hv.aestronglyMeasurable]
  simp only [Function.uncurry,SAT.avoid,SAT.stay,sub_sub_cancel,mul_pow,SAT.independent]
  rw [integral_prod_mul (fun x : UnitInterval => x.val^(n+1)) (fun x : UnitInterval => x.val^(n+1)),sq]
  rfl

#print axioms warning_coord
end Response.SATModel.Field
