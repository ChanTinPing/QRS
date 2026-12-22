module

public import BookPrivateCavityTape
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
variable {E T : Type} [DecidableEq T]

noncomputable def Catalog.gatedTapeLaw (C : Catalog (E := E) (T := T)) (μ : T→Measure ℝ) :
    (n : ℕ) → (e : E) → (p : Option T) → Measure (C.PrivateTape n e p)
  | 0, _, _ => (Measure.dirac PUnit.unit : Measure PUnit)
  | n+1, e, p => by
    change Measure ((a : C.privateOffers e p) → ℝ ×
      (C.PrivateTape n (C.left e a.1) (some a.1) ×
       C.PrivateTape n (C.right e a.1) (some a.1)))
    exact Measure.pi fun a => (μ a.1).prod
      ((C.gatedTapeLaw μ n (C.left e a.1) (some a.1)).prod
       (C.gatedTapeLaw μ n (C.right e a.1) (some a.1)))

instance Catalog.gatedTapeLaw_probability (C : Catalog (E := E) (T := T)) (μ : T→Measure ℝ)
    [hμ : ∀ a, IsProbabilityMeasure (μ a)] :
    ∀ n e p, IsProbabilityMeasure (C.gatedTapeLaw μ n e p)
  | 0, e, p => by rw [Catalog.gatedTapeLaw]; exact ⟨Measure.dirac_apply_of_mem (Set.mem_univ _)⟩
  | n+1, e, p => by
    rw [Catalog.gatedTapeLaw]

    let law := fun (a : C.privateOffers e p) => (μ a.1).prod
      ((C.gatedTapeLaw μ n (C.left e a.1) (some a.1)).prod
       (C.gatedTapeLaw μ n (C.right e a.1) (some a.1)))
    change IsProbabilityMeasure (Measure.pi law)
    let instProb : ∀ a, IsProbabilityMeasure (law a) := fun a => by
      let := C.gatedTapeLaw_probability μ n (C.left e a.1) (some a.1)
      let := C.gatedTapeLaw_probability μ n (C.right e a.1) (some a.1)
      dsimp [law]
      infer_instance
    let : ∀ a, SigmaFinite (law a) := fun a => by
      let := instProb a
      infer_instance
    exact Measure.pi.instIsProbabilityMeasure law

def Catalog.gatedSurvives (C : Catalog (E := E) (T := T)) :
    ∀ n e p, ℝ → C.PrivateTape n e p → Prop
  | 0, _, _, _, _ => True
  | n+1, e, p, t, x => by
    change ((a : C.privateOffers e p) → ℝ ×
      (C.PrivateTape n (C.left e a.1) (some a.1) ×
       C.PrivateTape n (C.right e a.1) (some a.1))) at x
    exact ∀ a : C.privateOffers e p, ¬ ((x a).1 = 0 ∨ ((x a).1 ∈ Ioc 0 t ∧
      C.gatedSurvives n (C.left e a.1) (some a.1) (x a).1 (x a).2.1 ∧
      C.gatedSurvives n (C.right e a.1) (some a.1) (x a).1 (x a).2.2))

theorem measurable_gated_survival (C : Catalog (E := E) (T := T)) (n : ℕ) :
    ∀ e p, MeasurableSet {x : ℝ × C.PrivateTape n e p | C.gatedSurvives n e p x.1 x.2} := by
  induction n with
  | zero =>
    intro e p
    simpa only [Catalog.gatedSurvives, Set.ofPred_true] using
      (MeasurableSet.univ : MeasurableSet (univ : Set (ℝ × C.PrivateTape 0 e p)))
  | succ n ih =>
    intro e p
    change MeasurableSet {x : ℝ × C.PrivateTape (n+1) e p |
      ∀ a : C.privateOffers e p, ¬ ((x.2 a).1 = 0 ∨ ((x.2 a).1 ∈ Ioc 0 x.1 ∧
        C.gatedSurvives n (C.left e a.1) (some a.1) (x.2 a).1 (x.2 a).2.1 ∧
        C.gatedSurvives n (C.right e a.1) (some a.1) (x.2 a).1 (x.2 a).2.2))}
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro a
    have hm : Measurable (fun x : ℝ × C.PrivateTape (n+1) e p => x.2 a) :=
      (measurable_pi_apply a).comp measurable_snd
    have hclk : Measurable (fun x : ℝ × C.PrivateTape (n+1) e p => (x.2 a).1) :=
      measurable_fst.comp hm
    rw [← Set.compl_ofPred]
    apply MeasurableSet.compl
    rw [Set.ofPred_or]
    apply (measurableSet_eq_fun hclk measurable_const).union
    simp only [Set.mem_Ioc]
    rw [Set.ofPred_and, Set.ofPred_and, Set.ofPred_and]
    refine ((measurableSet_lt measurable_const hclk).inter
      (measurableSet_le hclk measurable_fst)).inter ?_
    exact ((ih (C.left e a.1) (some a.1)).preimage
       (hclk.prodMk (measurable_fst.comp (measurable_snd.comp hm)))).inter
       ((ih (C.right e a.1) (some a.1)).preimage
       (hclk.prodMk (measurable_snd.comp (measurable_snd.comp hm))))


end
end JSP960.BookPrivateCavity
