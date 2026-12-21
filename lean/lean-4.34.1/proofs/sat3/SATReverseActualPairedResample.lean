module

public import SATReverseSpineRealCharge
public import SATReverseActualFixedLeaf
public import Mathlib.Analysis.SpecificLimits.Normed
@[expose] public section

/-! The geometric Hellinger comparison lands in the actual tagged
bare-window counting experiment. The replacement leaf is sampled
independently under its real stationary law. -/
noncomputable section
open scoped Classical ENNReal Topology
open Filter Set MeasureTheory Real Response.ER Response.SAT
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def literalHellingerPay (n : ℕ) (newField : UnitInterval) (w : FieldWindow n) : ℝ≥0∞ :=
  literalSpineRead n (fun p =>
    let z := toConditionalSpine n (literalSpineReverse n p.2)
    ENNReal.ofReal (bernRootSq (spineOut n p.1 z).val (spineOut n newField z).val)) w

def actualPairedResample (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ y,∫⁻ w,literalHellingerPay n y w ∂(bareWindowLaw n).toMeasure ∂Boundary.prior.toMeasure

def hellingerConstant (η : ℝ) : ℝ :=
  (π/2)^2*((max 1 η⁻¹)*(max 1 η))

theorem hellingerConstant_nonneg (η : ℝ) : 0≤hellingerConstant η :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (zero_le_one.trans (le_max_left _ _))
    (zero_le_one.trans (le_max_left _ _)))

theorem conditional_spineHellinger :
    ∃ η : ℝ,0<η ∧ ∀ n : ℕ,∀ x y : UnitInterval,x.val<1 → y.val<1 →
      (∫⁻ p,ENNReal.ofReal (bernRootSq (spineOut n x p).val (spineOut n y p).val) ∂spineLaw n)≤
        ENNReal.ofReal (hellingerConstant η*(999/1000:ℝ)^n) := by
  obtain ⟨η,hη,hFee⟩ := realSpine_derivative_paid
  refine ⟨η,hη,fun n x y hx hy => ?_⟩
  let T := spineMobius n
  let P := fun p : Spine n => bernRootSq (T p |>.eval x.val) (T p |>.eval y.val)
  let R := fun p : Spine n => bernRootSq (spineOut n x p).val (spineOut n y p).val
  have hEq : P=ᵐ[spineLaw n]R := by
    filter_upwards [spineGood_ae n] with p hp
    unfold P R T
    rw [(spine_coupled_eq n p hp x hx).1,(spine_coupled_eq n p hp y hy).1]
  have hRm : Measurable R := by
    have hx' : Measurable (fun p : Spine n => (spineOut n x p).val) :=
      measurable_subtypeVal.comp ((spineOut_measurable n).comp measurable_prodMk_left)
    have hy' : Measurable (fun p : Spine n => (spineOut n y p).val) :=
      measurable_subtypeVal.comp ((spineOut_measurable n).comp measurable_prodMk_left)
    unfold R bernRootSq
    fun_prop
  have hR0 (p : Spine n) : 0≤R p := (bernRootSq_bounded (spineOut n x p).property (spineOut n y p).property).1
  have hRi : Integrable R (spineLaw n) :=
    (integrable_const (2:ℝ)).mono' hRm.aestronglyMeasurable
      (Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (hR0 p)]
        exact (bernRootSq_bounded (spineOut n x p).property (spineOut n y p).property).2)
  have hc := spineCoeff_measurable n
  have hp : ∀ᵐ p ∂spineLaw n, (∀ t∈Icc (0:ℝ) 1,0<(T p).den t) ∧
      (T p).eval 0∈Icc 0 1 ∧ (T p).eval 1∈Icc 0 1 := by
    filter_upwards [spineGood_ae n] with p hp
    exact ⟨fun t ht => (spine_mobius_range n p hp ht).1,
      (spine_mobius_range n p hp ⟨le_rfl,zero_le_one⟩).2,
      (spine_mobius_range n p hp ⟨zero_le_one,le_rfl⟩).2⟩
  have hh := mobiusPathHellinger (μ:=spineLaw n) (T:=T)
    (X:=fun _ => x.val) (Y:=fun _ => y.val) hη (pow_nonneg (by norm_num) n)
    hc.fst hc.snd.fst hc.snd.snd.fst hc.snd.snd.snd
    measurable_const measurable_const (Eventually.of_forall fun _ => ⟨x.property,y.property⟩) hp
    (hFee n)
  change (∫ p,P p ∂spineLaw n)≤_ at hh
  rw [integral_congr_ae hEq] at hh
  change (∫⁻ p,ENNReal.ofReal (R p) ∂spineLaw n)≤_
  rw [← ofReal_integral_eq_lintegral_ofReal hRi (Eventually.of_forall hR0)]
  exact ENNReal.ofReal_le_ofReal (hh.trans_eq (by unfold hellingerConstant; ring))

theorem actualPairedResample_geometric :
    ∃ C : ℝ,0≤C ∧ ∀ n : ℕ,actualPairedResample n≤ENNReal.ofReal (C*(999/1000:ℝ)^n) := by
  obtain ⟨η,hη,h⟩ := conditional_spineHellinger
  refine ⟨hellingerConstant η,hellingerConstant_nonneg η,fun n => ?_⟩
  let B := ENNReal.ofReal (hellingerConstant η*(999/1000:ℝ)^n)
  unfold actualPairedResample
  refine (lintegral_mono_ae (g := fun _ => B) ?_).trans ?_
  swap
  · simp [B]
  filter_upwards [Boundary.in_box.2.1.1] with y hy
  let G := fun p : UnitInterval×Spine n =>
    ENNReal.ofReal (bernRootSq (spineOut n p.1 p.2).val (spineOut n y p.2).val)
  have hG : Measurable G := by
    have h1 : Measurable (fun p : UnitInterval×Spine n => (spineOut n p.1 p.2).val) :=
      measurable_subtypeVal.comp (spineOut_measurable n)
    have h2 : Measurable (fun p : UnitInterval×Spine n => (spineOut n y p.2).val) :=
      measurable_subtypeVal.comp ((spineOut_measurable n).comp
        (measurable_const.prodMk measurable_snd))
    unfold G bernRootSq
    fun_prop
  change (∫⁻ w,literalSpineRead n (fun z => G (z.1,toConditionalSpine n
    (literalSpineReverse n z.2))) w ∂(bareWindowLaw n).toMeasure)≤B
  rw [lemma_actualCondSpine_hist n hG,lintegral_prod _ hG.aemeasurable]
  refine (lintegral_mono_ae (g := fun _ => B) ?_).trans ?_
  swap
  · simp [B]
  filter_upwards [Boundary.in_box.2.1.1] with x hx
  exact h n x y hx hy

theorem actualPairedResample_square_summable :
    Summable (fun n => (actualPairedResample n).toReal) := by
  obtain ⟨C,hC,h⟩ := actualPairedResample_geometric
  refine Summable.of_nonneg_of_le (fun n => ENNReal.toReal_nonneg) (fun n => ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤999/1000)
      (by norm_num : (999/1000:ℝ)<1)).mul_left C)
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h n)
  rwa [ENNReal.toReal_ofReal (mul_nonneg hC (pow_nonneg (by norm_num) _))] at he

#print axioms actualPairedResample_geometric
#print axioms actualPairedResample_square_summable
end Response.SATModel.ReverseReport

