module

public import BookPrivateCavitySameMStaticTrueDegreeGateRegularTape
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter intervalIntegral
open scoped ENNReal BigOperators Topology
noncomputable section
variable {E T : Type} [DecidableEq T]

theorem degree_gate_regular_product_toReal (C : Catalog (E := E) (T := T))
    (τ : T) (a : ℝ≥0∞) [Fact (a≤1)] (n : ℕ) (e : E) (p : Option T) (t : ℝ) :
    let μ := degreeGateFixedTypeClock τ a
    (C.gatedMass μ (n+1) e p t).toReal =
      (if τ∈C.privateOffers e p then (1-a).toReal else 1)*
        ∏ q∈C.privateOffers e p,(1-(C.gatedRegularHit μ n e q t).toReal) := by
  intro μ
  rw [degree_gate_actual_regular_product C τ a,ENNReal.toReal_mul,ENNReal.toReal_prod]
  congr 1
  · split_ifs <;> simp
  · apply prod_congr rfl
    intro q _
    rw [ENNReal.toReal_sub_of_le (gated_regular_hit_le_one C μ n e q t) ENNReal.one_ne_top,ENNReal.toReal_one]

private theorem degree_gate_clock_inter_clip (t : ℝ) : Ioc (0:ℝ) t∩Ioc 0 1=Ioc 0 (clipTime t:ℝ) := by
  ext x
  change (0<x ∧ x≤t) ∧ (0<x ∧ x≤1) ↔ 0<x ∧ x≤max 0 (min t 1)
  constructor
  · rintro ⟨⟨hx,ht⟩,_,h1⟩
    exact ⟨hx,(le_min ht h1).trans (le_max_right _ _)⟩
  · rintro ⟨hx,h⟩
    rcases le_max_iff.mp h with h|h
    · exact False.elim ((not_le_of_gt hx) h)
    · exact ⟨⟨hx,(le_min_iff.mp h).1⟩,hx,(le_min_iff.mp h).2⟩

theorem degree_gate_regular_hit_toReal_integral (C : Catalog (E := E) (T := T))
    (μ : T→Measure ℝ) [∀ q,IsProbabilityMeasure (μ q)]
    (n : ℕ) (e : E) (q : T) (t : ℝ)
    (hc : ∀ g : E,Continuous (fun x => (C.gatedMass μ n g (some q) x).toReal)) :
    (C.gatedRegularHit μ n e q t).toReal =
      ∫ x in (0:ℝ)..(clipTime t:ℝ),
        (C.gatedMass μ n (C.left e q) (some q) x).toReal*
        (C.gatedMass μ n (C.right e q) (some q) x).toReal := by
  let l x := C.gatedMass μ n (C.left e q) (some q) x
  let r x := C.gatedMass μ n (C.right e q) (some q) x
  let F x := (l x).toReal*(r x).toReal
  have hF : Continuous F := (hc _).mul (hc _)
  have hFX : Integrable F (volume.restrict (Ioc (0:ℝ) (clipTime t:ℝ))) :=
    (hF.intervalIntegrable _ _).1
  have hFnon : 0≤ᵐ[volume.restrict (Ioc (0:ℝ) (clipTime t:ℝ))] F :=
    Eventually.of_forall (fun x=>mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hENN (x : ℝ) : ENNReal.ofReal (F x)=l x*r x := by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal,ENNReal.ofReal_toReal]
    all_goals exact measure_ne_top _ _
  change (∫⁻ x in Ioc 0 t,l x*r x ∂clockMeasure).toReal = _
  simp only [clockMeasure,Measure.restrict_restrict measurableSet_Ioc,degree_gate_clock_inter_clip]
  simp_rw [←hENN]
  rw [←ofReal_integral_eq_lintegral_ofReal hFX hFnon,ENNReal.toReal_ofReal,
    intervalIntegral.integral_of_le (clipTime t).2.1]
  exact integral_nonneg_of_ae hFnon

theorem degree_gate_regular_mass_continuous (C : Catalog (E := E) (T := T))
    (τ : T) (a : ℝ≥0∞) [Fact (a≤1)] (n : ℕ) (e : E) (p : Option T) :
    Continuous (fun t=>(C.gatedMass (degreeGateFixedTypeClock τ a) n e p t).toReal) := by
  induction n generalizing e p with
  | zero =>
    convert (continuous_const : Continuous (fun _ : ℝ => (1:ℝ))) using 1
    funext t
    simp [Catalog.gatedMass,Catalog.gatedSurvives,Catalog.gatedTapeLaw,Measure.dirac_apply_of_mem (mem_univ _)]
    exact congrArg ENNReal.toReal (measure_univ (μ:=Measure.dirac PUnit.unit))
  | succ n ih =>
    simp_rw [degree_gate_regular_product_toReal C τ a]
    refine continuous_const.mul (continuous_finset_prod _ fun q _=>continuous_const.sub ?_)
    simp_rw [degree_gate_regular_hit_toReal_integral C _ n e q _ (fun g=>ih g (some q))]
    have hF : Continuous (fun x=>
      (C.gatedMass (degreeGateFixedTypeClock τ a) n (C.left e q) (some q) x).toReal*
      (C.gatedMass (degreeGateFixedTypeClock τ a) n (C.right e q) (some q) x).toReal) :=
      (ih _ _).mul (ih _ _)
    exact (continuous_primitive (fun _ _=>hF.intervalIntegrable _ _) 0).comp
      (continuous_subtype_val.comp continuous_clipTime)
end
end JSP960.BookPrivateCavity
