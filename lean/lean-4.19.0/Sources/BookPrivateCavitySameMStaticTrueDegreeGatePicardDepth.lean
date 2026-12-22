module

public import BookPrivateCavitySameMStaticTrueDegreeGateRegularReal
public import BookPrivateCavitySameMStaticTrueDegreeGateRegODE
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter intervalIntegral
open scoped ENNReal BigOperators Topology
noncomputable section
variable {E T : Type} [DecidableEq T]

def Catalog.degreeGateChildWeight (C : Catalog (E := E) (T := T)) (τ : T)
    (a : ℝ≥0∞) (e : E) (q : T) : ℝ :=
  let w (g : E) := if τ∈C.privateOffers g (some q) then (1-a).toReal else 1
  w (C.left e q)*w (C.right e q)

theorem degree_gate_child_weight_unit (C : Catalog (E := E) (T := T)) (τ : T) (a : ℝ≥0∞)
    (e : E) (q : T) : C.degreeGateChildWeight τ a e q∈Set.Icc 0 1 := by
  unfold Catalog.degreeGateChildWeight
  dsimp only
  have h1 : (1-a).toReal≤1 := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top
      (tsub_le_self : 1-a≤1)
  split_ifs <;> constructor <;> try positivity
  · exact (mul_le_of_le_one_left ENNReal.toReal_nonneg h1).trans h1
  · simpa using h1
  · simpa using h1
  · norm_num

def Catalog.degreeGateWeighted (C : Catalog (E := E) (T := T)) (τ : T) (a : ℝ≥0∞)
    (f : E→T→ℝ→ℝ) (e : E) (q : T) (t : ℝ) : ℝ :=
  C.degreeGateChildWeight τ a e q *
    (C.omit f (C.left e q) q t*C.omit f (C.right e q) q t)

theorem degree_gate_weighted_lipschitz (C : Catalog (E := E) (T := T)) (τ : T) (a : ℝ≥0∞)
    (f g : E→T→ℝ→ℝ) (t B δ : ℝ) (hδ : 0≤δ)
    (hB : ∀ e,(C.offers e).card≤B)
    (hf : ∀ e q,0≤f e q t ∧ f e q t≤1)
    (hg : ∀ e q,0≤g e q t ∧ g e q t≤1)
    (hd : ∀ e q,|f e q t-g e q t|≤δ) (e : E) (q : T) :
    |C.degreeGateWeighted τ a f e q t-C.degreeGateWeighted τ a g e q t|≤2*B*δ := by
  unfold Catalog.degreeGateWeighted
  rw [←mul_sub,abs_mul,abs_of_nonneg (degree_gate_child_weight_unit C τ a e q).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (degree_gate_child_weight_unit C τ a e q).2).trans
    (paired_lipschitz C f g t B δ hδ hB hf hg hd e q)

theorem degree_gate_actual_regular_successor (C : Catalog (E := E) (T := T))
    (τ : T) (a : ℝ≥0∞) [Fact (a≤1)] (n : ℕ) (e : E) (q : T) (t : ℝ)
    (ht : t∈Set.Icc 0 1) :
    let μ := degreeGateFixedTypeClock τ a
    let R (g : E) (b : T) (x : ℝ) := (C.gatedRegularHit μ n g b x).toReal
    (C.gatedRegularHit μ (n+1) e q t).toReal =
      ∫ x in (0:ℝ)..t,C.degreeGateWeighted τ a R e q x := by
  intro μ R
  rw [degree_gate_regular_hit_toReal_integral C μ (n+1) e q t
    (fun g=>degree_gate_regular_mass_continuous C τ a (n+1) g (some q)),clipTime_of_mem ht]
  apply intervalIntegral.integral_congr
  intro x _
  change (C.gatedMass (degreeGateFixedTypeClock τ a) (n+1) (C.left e q) (some q) x).toReal *
    (C.gatedMass (degreeGateFixedTypeClock τ a) (n+1) (C.right e q) (some q) x).toReal = _
  rw [degree_gate_regular_product_toReal C τ a,degree_gate_regular_product_toReal C τ a]
  dsimp only [Catalog.degreeGateWeighted,Catalog.degreeGateChildWeight,Catalog.omit,R,Catalog.privateOffers]
  ring

theorem degree_gate_regular_hit_time_upper (C : Catalog (E := E) (T := T))
    (μ : T→Measure ℝ) [∀ q,IsProbabilityMeasure (μ q)]
    (n : ℕ) (e : E) (q : T) (t : ℝ) (ht : t∈Set.Icc 0 1) :
    0≤(C.gatedRegularHit μ n e q t).toReal ∧ (C.gatedRegularHit μ n e q t).toReal≤t := by
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  have hM (g : E) (x : ℝ) : C.gatedMass μ n g (some q) x≤1 := prob_le_one
  have hI : C.gatedRegularHit μ n e q t≤clockMeasure (Ioc 0 t) := by
    refine (lintegral_mono (fun x=>(mul_le_of_le_one_left zero_le (hM _ _)).trans (hM _ _))).trans ?_
    simp
  have hTime : clockMeasure (Ioc 0 t)=ENNReal.ofReal t := by
    simp [clockMeasure,Measure.restrict_apply,inter_eq_left.mpr (Ioc_subset_Ioc_right ht.2),Real.volume_Ioc]
  rw [hTime] at hI
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hI
  rwa [ENNReal.toReal_ofReal ht.1] at h
end
end JSP960.BookPrivateCavity
