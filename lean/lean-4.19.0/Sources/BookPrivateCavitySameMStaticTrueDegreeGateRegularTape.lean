module

public import BookPrivateCavitySameMStaticTrueDegreeGateClockMixture
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset
open scoped ENNReal BigOperators
noncomputable section
variable {E T : Type} [DecidableEq T]

def Catalog.gatedMass (C : Catalog (E := E) (T := T)) (μ : T→Measure ℝ)
    (n : ℕ) (e : E) (p : Option T) (t : ℝ) : ℝ≥0∞ :=
  (C.gatedTapeLaw μ n e p) {x | C.gatedSurvives n e p t x}

def Catalog.gatedRegularHit (C : Catalog (E := E) (T := T)) (μ : T→Measure ℝ)
    (n : ℕ) (e : E) (q : T) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ioc 0 t,C.gatedMass μ n (C.left e q) (some q) x*
    C.gatedMass μ n (C.right e q) (some q) x ∂clockMeasure

theorem gated_regular_hit_le_one (C : Catalog (E := E) (T := T)) (μ : T→Measure ℝ)
    [∀ q, IsProbabilityMeasure (μ q)] (n : ℕ) (e : E) (q : T) (t : ℝ) :
    C.gatedRegularHit μ n e q t ≤ 1 := by
  have hM (e' : E) (x : ℝ) : C.gatedMass μ n e' (some q) x≤1 := prob_le_one
  refine (lintegral_mono (fun x=>(mul_le_mul' (hM _ _) (hM _ _)).trans_eq (one_mul _))).trans ?_
  simpa only [lintegral_const,one_mul,Measure.restrict_apply_univ] using
    (prob_le_one : clockMeasure (Ioc 0 t)≤1)

theorem degree_gate_actual_regular_product (C : Catalog (E := E) (T := T))
    (τ : T) (a : ℝ≥0∞) [Fact (a≤1)] (n : ℕ) (e : E) (p : Option T) (t : ℝ) :
    let μ := degreeGateFixedTypeClock τ a
    C.gatedMass μ (n+1) e p t =
      (if τ∈C.privateOffers e p then 1-a else 1)*
        ∏ q∈C.privateOffers e p,(1-C.gatedRegularHit μ n e q t) := by
  intro μ
  rw [Catalog.gatedMass,gated_tape_survival_product]
  have hFactor (q : C.privateOffers e p) :
      1-C.gatedBranchLaw μ n e q.1 (C.gatedHit n e q.1 t) =
        (if q.1=τ then 1-a else 1)*(1-C.gatedRegularHit μ n e q.1 t) := by
    have h := degree_gate_gated_branch_regular_factor C τ a n e q.1 t
    change 1-C.gatedBranchLaw μ n e q.1 (C.gatedHit n e q.1 t) =
      (1-(if q.1=τ then a else 0))*(1-C.gatedRegularHit μ n e q.1 t) at h
    have hb : (1 : ℝ≥0∞)-(if q.1=τ then a else 0) = (if q.1=τ then 1-a else 1) := by
      split_ifs <;> simp
    rw [hb] at h
    exact h
  simp_rw [hFactor]
  rw [prod_mul_distrib]
  rw [univ_eq_attach,prod_attach (C.privateOffers e p) (fun q=> if q=τ then (1-a) else 1)]
  rw [prod_attach (C.privateOffers e p) (fun q=>1-C.gatedRegularHit μ n e q t)]
  rw [Finset.prod_ite_eq']
end
end JSP960.BookPrivateCavity
