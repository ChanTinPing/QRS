module

public import BookPrivateCavitySameMStaticTrueDegreeGateRegularReal
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter
open scoped ENNReal BigOperators Topology Classical
noncomputable section
variable {E T : Type} [DecidableEq T]

def Catalog.degreeGateOffPathEvent (C : Catalog (E := E) (T := T)) (n : ℕ)
    (e : E) (p : Option T) (D : Finset T) (t : ℝ) :
    Set (C.PrivateTape (n+1) e p) :=
  {x | ∀ a : C.privateOffers e p,a.1∉D→ x a∉C.gatedHit n e a.1 t}

theorem degree_gate_off_path_fail_measure (C : Catalog (E := E) (T := T))
    (μ : T→Measure ℝ) [∀ q,IsProbabilityMeasure (μ q)] (n : ℕ)
    (e : E) (p : Option T) (D : Finset T) (t : ℝ) :
    (C.gatedTapeLaw μ (n+1) e p) (C.degreeGateOffPathEvent n e p D t) =
      ∏ q∈(C.privateOffers e p)\D, (1-C.gatedBranchLaw μ n e q (C.gatedHit n e q t)) := by
  let H (q : C.privateOffers e p) :=
    if q.1∈D then Set.univ else (C.gatedHit n e q.1 t)ᶜ
  have hH (q : C.privateOffers e p) : MeasurableSet (H q) := by
    unfold H
    split
    · exact MeasurableSet.univ
    · exact (measurable_gated_hit C n e q.1 t).compl
  have hh : C.degreeGateOffPathEvent n e p D t=Set.univ.pi H := by
    ext x
    simp only [Catalog.degreeGateOffPathEvent,mem_setOf_eq,mem_univ_pi]
    constructor
    · intro hx q
      by_cases h : q.1∈D
      · simp [H,h]
      · simpa [H,h] using hx q h
    · intro hx q h
      simpa [H,h] using hx q
  rw [hh,Catalog.gatedTapeLaw]
  change (Measure.pi fun q : C.privateOffers e p=>C.gatedBranchLaw μ n e q.1) (Set.univ.pi H)=_
  rw [Measure.pi_pi]
  have hP (q : C.privateOffers e p) :
      C.gatedBranchLaw μ n e q.1 (H q)=
        (if q.1∈D then 1 else 1-C.gatedBranchLaw μ n e q.1 (C.gatedHit n e q.1 t)) := by
    by_cases h : q.1∈D
    · simp [H,h]
    · simp only [H,if_neg h]
      rw [measure_compl (measurable_gated_hit C n e q.1 t) (measure_ne_top _ _),measure_univ]
  simp_rw [hP]
  rw [←Finset.prod_subtype (C.privateOffers e p) (fun _=>Iff.rfl) (fun q=>if q∈D then 1 else 1-C.gatedBranchLaw μ n e q (C.gatedHit n e q t))]
  rw [show (C.privateOffers e p)\D=(C.privateOffers e p).filter (fun q=>q∉D) by ext; simp,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro q _
  by_cases h : q∈D <;> simp [h]

theorem degree_gate_off_path_regular_upper (C : Catalog (E := E) (T := T))
    (τ : T) (a : ℝ≥0∞) [Fact (a≤1)] (n : ℕ) (e : E) (p : Option T) (D : Finset T) (t : ℝ) :
    let μ := degreeGateFixedTypeClock τ a
    ((C.gatedTapeLaw μ (n+1) e p) (C.degreeGateOffPathEvent n e p D t)).toReal ≤
      ∏ q∈(C.privateOffers e p)\D,(1-(C.gatedRegularHit μ n e q t).toReal) := by
  intro μ
  rw [degree_gate_off_path_fail_measure,ENNReal.toReal_prod]
  apply Finset.prod_le_prod (fun _ _=>ENNReal.toReal_nonneg)
  intro q _
  have he := degree_gate_gated_branch_regular_factor C τ a n e q t
  change 1-C.gatedBranchLaw μ n e q (C.gatedHit n e q t) =
    (1-(if q=τ then a else 0))*(1-C.gatedRegularHit μ n e q t) at he
  rw [he,ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le (gated_regular_hit_le_one C μ n e q t) ENNReal.one_ne_top,ENNReal.toReal_one]
  apply mul_le_of_le_one_left
  · exact sub_nonneg.mpr (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (gated_regular_hit_le_one C μ n e q t))
  · simpa using ENNReal.toReal_mono ENNReal.one_ne_top (tsub_le_self : 1-(if q=τ then a else 0)≤1)

end
end JSP960.BookPrivateCavity
