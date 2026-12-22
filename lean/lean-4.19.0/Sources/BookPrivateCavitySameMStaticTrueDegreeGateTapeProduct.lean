module

public import BookPrivateCavitySameMStaticTrueDegreeGateTape
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
variable {E T : Type} [DecidableEq T]

def Catalog.gatedChild (C : Catalog (E := E) (T := T)) (n : ℕ) (e : E) (a : T) :
    Set (ℝ × C.PrivateTape n e (some a)) :=
  {x | C.gatedSurvives n e (some a) x.1 x.2}

def Catalog.gatedHit (C : Catalog (E := E) (T := T)) (n : ℕ) (e : E) (a : T) (t : ℝ) :
    Set (ℝ × (C.PrivateTape n (C.left e a) (some a) × C.PrivateTape n (C.right e a) (some a))) :=
  (Prod.fst ⁻¹' {0}) ∪ pairedEvent (C.gatedChild n (C.left e a) a) (C.gatedChild n (C.right e a) a) t

def Catalog.gatedBranchLaw (C : Catalog (E := E) (T := T)) (μ : T→Measure ℝ)
    (n : ℕ) (e : E) (a : T) :
    Measure (ℝ × (C.PrivateTape n (C.left e a) (some a) × C.PrivateTape n (C.right e a) (some a))) :=
  (μ a).prod ((C.gatedTapeLaw μ n (C.left e a) (some a)).prod
    (C.gatedTapeLaw μ n (C.right e a) (some a)))

theorem measurable_gated_hit (C : Catalog (E := E) (T := T))
    (n : ℕ) (e : E) (a : T) (t : ℝ) : MeasurableSet (C.gatedHit n e a t) :=
  ((measurableSet_singleton _).preimage measurable_fst).union
    (measurable_pairedEvent _ _ _ (measurable_gated_survival _ _ _ _) (measurable_gated_survival _ _ _ _))

instance Catalog.gatedBranchLaw_probability (C : Catalog (E := E) (T := T))
    (μ : T→Measure ℝ) [∀ a, IsProbabilityMeasure (μ a)]
    (n : ℕ) (e : E) (a : T) : IsProbabilityMeasure (C.gatedBranchLaw μ n e a) := by
  unfold Catalog.gatedBranchLaw
  infer_instance

/-- Exact independent product of candidate failures, with per-type time-zero atoms. -/
theorem gated_tape_survival_product (C : Catalog (E := E) (T := T))
    (μ : T→Measure ℝ) [∀ a, IsProbabilityMeasure (μ a)]
    (n : ℕ) (e : E) (p : Option T) (t : ℝ) :
    (C.gatedTapeLaw μ (n+1) e p) {x | C.gatedSurvives (n+1) e p t x} =
      ∏ a : C.privateOffers e p, (1-C.gatedBranchLaw μ n e a.1 (C.gatedHit n e a.1 t)) := by
  let H := fun a : C.privateOffers e p => C.gatedHit n e a.1 t
  have hE : {x | C.gatedSurvives (n+1) e p t x} = univ.pi (fun a=> (H a)ᶜ) := by
    ext x
    change C.gatedSurvives (n+1) e p t x ↔
      ∀ a ∈ (univ : Set (C.privateOffers e p)), (x a) ∈ (H a)ᶜ
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_implies,Set.mem_compl_iff,
      Catalog.gatedSurvives,H,Catalog.gatedHit,Catalog.gatedChild,
      Set.mem_union,Set.mem_preimage,Set.mem_singleton_iff,pairedEvent]
    rfl
  rw [hE,Catalog.gatedTapeLaw]
  exact private_all_fail _ _ (fun a=>measurable_gated_hit C n e a.1 t)

/-- For each candidate, its atom kills directly; the regular hit is
the integral over the positive clock of two independent child survival masses. -/
theorem gated_branch_exact (C : Catalog (E := E) (T := T))
    (μ : T→Measure ℝ) [∀ a, IsProbabilityMeasure (μ a)]
    (n : ℕ) (e : E) (a : T) (t : ℝ) :
    C.gatedBranchLaw μ n e a (C.gatedHit n e a t) =
      μ a {0} + ∫⁻ x in Ioc 0 t,
        C.gatedTapeLaw μ n (C.left e a) (some a)
          (Prod.mk x ⁻¹' C.gatedChild n (C.left e a) a) *
        C.gatedTapeLaw μ n (C.right e a) (some a)
          (Prod.mk x ⁻¹' C.gatedChild n (C.right e a) a) ∂μ a := by
  let B := pairedEvent (C.gatedChild n (C.left e a) a) (C.gatedChild n (C.right e a) a) t
  have hB : MeasurableSet B :=
    measurable_pairedEvent _ _ _ (measurable_gated_survival _ _ _ _) (measurable_gated_survival _ _ _ _)
  have hDis : Disjoint (Prod.fst ⁻¹' {(0:ℝ)}) B := by
    rw [Set.disjoint_left]
    rintro ⟨x,y⟩ hx hy
    have hx' : x=0 := hx
    have hp : 0<x := hy.1.1
    exact hp.ne' hx'
  unfold Catalog.gatedHit
  rw [measure_union hDis hB]
  unfold Catalog.gatedBranchLaw
  have hPair := paired_hit_mass (μ a)
    (C.gatedTapeLaw μ n (C.left e a) (some a)) (C.gatedTapeLaw μ n (C.right e a) (some a))
    (C.gatedChild n (C.left e a) a) (C.gatedChild n (C.right e a) a) t
    (measurable_gated_survival C n (C.left e a) (some a))
    (measurable_gated_survival C n (C.right e a) (some a))
  change (_ : ℝ≥0∞) + _ = _
  rw [hPair]
  congr 1
  rw [show Prod.fst ⁻¹' {(0:ℝ)} = {0} ×ˢ Set.univ from by ext; simp]
  simp [Measure.prod_prod]
end
end JSP960.BookPrivateCavity
