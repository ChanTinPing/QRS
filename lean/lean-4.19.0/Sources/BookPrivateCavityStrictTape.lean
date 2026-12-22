module

public import BookPrivateCavityTape
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped ENNReal

variable {E T : Type} [DecidableEq T]

/-- No exact threshold tie at any candidate, including recursive child
thresholds supplied by the first private clock. -/
def Catalog.noTapeTie (C : Catalog (E := E) (T := T)) :
    ∀ n e p, ℝ → C.PrivateTape n e p → Prop
  | 0, _, _, _, _ => True
  | n+1, e, p, t, x => by
    change ((a : C.privateOffers e p) → ℝ ×
      (C.PrivateTape n (C.left e a.1) (some a.1) ×
       C.PrivateTape n (C.right e a.1) (some a.1))) at x
    exact ∀ a : C.privateOffers e p, (x a).1 ≠ t ∧
      C.noTapeTie n (C.left e a.1) (some a.1) (x a).1 (x a).2.1 ∧
      C.noTapeTie n (C.right e a.1) (some a.1) (x a).1 (x a).2.2

theorem measurable_noTapeTie (C : Catalog (E := E) (T := T)) (n : ℕ) :
    ∀ e p, MeasurableSet {x : ℝ × C.PrivateTape n e p | C.noTapeTie n e p x.1 x.2} := by
  induction n with
  | zero =>
    intro e p
    simp [Catalog.noTapeTie]
  | succ n ih =>
    intro e p
    change MeasurableSet {x : ℝ × C.PrivateTape (n+1) e p | ∀ a : ↥(C.privateOffers e p),
      (x.2 a).1 ≠ x.1 ∧ C.noTapeTie n (C.left e a.1) (some a.1) (x.2 a).1 (x.2 a).2.1 ∧
      C.noTapeTie n (C.right e a.1) (some a.1) (x.2 a).1 (x.2 a).2.2}
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro a
    have hm : Measurable (fun x : ℝ × C.PrivateTape (n+1) e p => x.2 a) :=
      (measurable_pi_apply a).comp measurable_snd
    have hclk : Measurable (fun x : ℝ × C.PrivateTape (n+1) e p => (x.2 a).1) :=
      measurable_fst.comp hm
    exact (measurableSet_eq_fun hclk measurable_fst).compl.inter
      (((ih (C.left e a.1) (some a.1)).preimage
         (hclk.prodMk (measurable_fst.comp (measurable_snd.comp hm)))).inter
       ((ih (C.right e a.1) (some a.1)).preimage
         (hclk.prodMk (measurable_snd.comp (measurable_snd.comp hm)))))

theorem ae_clock_ne (t : ℝ) : ∀ᵐ x ∂clockMeasure, x ≠ t := by
  rw [ae_iff]
  simp [clockMeasure]

theorem ae_noTapeTie (C : Catalog (E := E) (T := T)) (n : ℕ) :
    ∀ e p t, ∀ᵐ x ∂C.privateTapeLaw n e p, C.noTapeTie n e p t x := by
  induction n with
  | zero => intro e p t; exact Eventually.of_forall fun _ => trivial
  | succ n ih =>
    intro e p t
    rw [Catalog.privateTapeLaw]
    change ∀ᵐ x ∂Measure.pi (fun a : C.privateOffers e p => C.branchLaw n e a.1),
      ∀ a : C.privateOffers e p, (x a).1 ≠ t ∧
        C.noTapeTie n (C.left e a.1) (some a.1) (x a).1 (x a).2.1 ∧
        C.noTapeTie n (C.right e a.1) (some a.1) (x a).1 (x a).2.2
    rw [Filter.eventually_all]
    intro a
    have hb : ∀ᵐ y ∂C.branchLaw n e a.1, y.1 ≠ t ∧
        C.noTapeTie n (C.left e a.1) (some a.1) y.1 y.2.1 ∧
        C.noTapeTie n (C.right e a.1) (some a.1) y.1 y.2.2 := by
      unfold Catalog.branchLaw
      apply (Measure.ae_prod_iff_ae_ae ?_).mpr
      · filter_upwards [ae_clock_ne t] with s hs
        exact (((Measure.quasiMeasurePreserving_fst.ae (ih _ _ s)).and
          (Measure.quasiMeasurePreserving_snd.ae (ih _ _ s)))).mono (fun _ h => ⟨hs,h⟩)
      · exact (measurableSet_eq_fun measurable_fst measurable_const).compl.inter
          (((measurable_noTapeTie C n _ _).preimage
            (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inter
          ((measurable_noTapeTie C n _ _).preimage
            (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  
    exact (Measure.tendsto_eval_ae_ae (i := a)
      (μ := fun a : C.privateOffers e p => C.branchLaw n e a.1)) hb

def Catalog.strictTapeSurvives (C : Catalog (E := E) (T := T)) :
    ∀ n e p, ℝ → C.PrivateTape n e p → Prop
  | 0, _, _, _, _ => True
  | n+1, e, p, t, x => by
    change ((a : C.privateOffers e p) → ℝ ×
      (C.PrivateTape n (C.left e a.1) (some a.1) ×
       C.PrivateTape n (C.right e a.1) (some a.1))) at x
    exact ∀ a : C.privateOffers e p, ¬ ((x a).1 ∈ Ioo 0 t ∧
      C.strictTapeSurvives n (C.left e a.1) (some a.1) (x a).1 (x a).2.1 ∧
      C.strictTapeSurvives n (C.right e a.1) (some a.1) (x a).1 (x a).2.2)


theorem strictTapeSurvives_iff (C : Catalog (E := E) (T := T)) (n : ℕ) :
    ∀ e p t (x : C.PrivateTape n e p), C.noTapeTie n e p t x →
      (C.strictTapeSurvives n e p t x ↔ C.tapeSurvives n e p t x) := by
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro e p t x hx
    simp only [Catalog.noTapeTie] at hx
    simp only [Catalog.strictTapeSurvives, Catalog.tapeSurvives]
    apply forall_congr'
    intro a
    obtain ⟨hclock,hleft,hright⟩ := hx a
    rw [ih _ _ _ _ hleft, ih _ _ _ _ hright]
    rw [show (x a).1 ∈ Ioo 0 t ↔ (x a).1 ∈ Ioc 0 t by
      exact and_congr_right (fun _ => ⟨le_of_lt, fun h => lt_of_le_of_ne h hclock⟩)]

theorem strictTapeSurvives_mass_eq (C : Catalog (E := E) (T := T)) (n : ℕ)
    (e : E) (p : Option T) (t : ℝ) :
    (C.privateTapeLaw n e p) {x | C.strictTapeSurvives n e p t x} =
      (C.privateTapeLaw n e p) {x | C.tapeSurvives n e p t x} := by
  apply measure_congr
  filter_upwards [ae_noTapeTie C n e p t] with x hx
  exact strictTapeSurvives_iff C n e p t x hx

end JSP960.BookPrivateCavity
