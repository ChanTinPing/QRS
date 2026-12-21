module

public import BookPrivateCavityLimit
public import BookPrivateCavityProbability
public import Mathlib.Tactic
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set intervalIntegral
open scoped ENNReal BigOperators Topology

variable {E T : Type} [DecidableEq T]

def Catalog.privateOffers (C : Catalog (E := E) (T := T)) (e : E) (p : Option T) : Finset T :=
  match p with
  | none => C.offers e
  | some a => (C.offers e).erase a

def Catalog.PrivateTape (C : Catalog (E := E) (T := T)) : ℕ → E → Option T → Type
  | 0, _, _ => PUnit
  | n+1, e, p =>
    (a : C.privateOffers e p) → ℝ ×
      (C.PrivateTape n (C.left e a.1) (some a.1) ×
       C.PrivateTape n (C.right e a.1) (some a.1))

instance Catalog.privateTapeMeasurableSpace (C : Catalog (E := E) (T := T)) :
    ∀ n e p, MeasurableSpace (C.PrivateTape n e p)
  | 0, _, _ => inferInstanceAs (MeasurableSpace PUnit)
  | n+1, e, p => by
    change MeasurableSpace ((a : C.privateOffers e p) → ℝ ×
      (C.PrivateTape n (C.left e a.1) (some a.1) ×
       C.PrivateTape n (C.right e a.1) (some a.1)))
    letI (a : C.privateOffers e p) := C.privateTapeMeasurableSpace n (C.left e a.1) (some a.1)
    letI (a : C.privateOffers e p) := C.privateTapeMeasurableSpace n (C.right e a.1) (some a.1)
    infer_instance

noncomputable def clockMeasure : Measure ℝ := volume.restrict (Ioc 0 1)

instance clockMeasure_isProbability : IsProbabilityMeasure clockMeasure :=
  ⟨by simp [clockMeasure, Measure.restrict_apply, Real.volume_Ioc]⟩

noncomputable def Catalog.privateTapeLaw (C : Catalog (E := E) (T := T)) :
    (n : ℕ) → (e : E) → (p : Option T) → Measure (C.PrivateTape n e p)
  | 0, _, _ => (Measure.dirac PUnit.unit : Measure PUnit)
  | n+1, e, p => by
    change Measure ((a : C.privateOffers e p) → ℝ ×
      (C.PrivateTape n (C.left e a.1) (some a.1) ×
       C.PrivateTape n (C.right e a.1) (some a.1)))
    exact Measure.pi fun a => clockMeasure.prod
      ((C.privateTapeLaw n (C.left e a.1) (some a.1)).prod
       (C.privateTapeLaw n (C.right e a.1) (some a.1)))

instance Catalog.privateTapeLaw_probability (C : Catalog (E := E) (T := T)) :
    ∀ n e p, IsProbabilityMeasure (C.privateTapeLaw n e p)
  | 0, e, p => by
    rw [Catalog.privateTapeLaw]
    exact ⟨Measure.dirac_apply_of_mem (Set.mem_univ _)⟩
  | n+1, e, p => by
    rw [Catalog.privateTapeLaw]

    let law := fun (a : C.privateOffers e p) => clockMeasure.prod
      ((C.privateTapeLaw n (C.left e a.1) (some a.1)).prod
       (C.privateTapeLaw n (C.right e a.1) (some a.1)))
    change IsProbabilityMeasure (Measure.pi law)
    let instProb : ∀ a, IsProbabilityMeasure (law a) := fun a => by
      let := C.privateTapeLaw_probability n (C.left e a.1) (some a.1)
      let := C.privateTapeLaw_probability n (C.right e a.1) (some a.1)
      dsimp [law]
      infer_instance
    let : ∀ a, SigmaFinite (law a) := fun a => by
      let := instProb a
      infer_instance
    exact Measure.pi.instIsProbabilityMeasure law

def Catalog.tapeSurvives (C : Catalog (E := E) (T := T)) :
    ∀ n e p, ℝ → C.PrivateTape n e p → Prop
  | 0, _, _, _, _ => True
  | n+1, e, p, t, x => by
    change ((a : C.privateOffers e p) → ℝ ×
      (C.PrivateTape n (C.left e a.1) (some a.1) ×
       C.PrivateTape n (C.right e a.1) (some a.1))) at x
    exact ∀ a : C.privateOffers e p, ¬ ((x a).1 ∈ Ioc 0 t ∧
      C.tapeSurvives n (C.left e a.1) (some a.1) (x a).1 (x a).2.1 ∧
      C.tapeSurvives n (C.right e a.1) (some a.1) (x a).1 (x a).2.2)

theorem measurable_tape_survival (C : Catalog (E := E) (T := T)) (n : ℕ) :
    ∀ e p, MeasurableSet {x : ℝ × C.PrivateTape n e p | C.tapeSurvives n e p x.1 x.2} := by
  induction n with
  | zero =>
    intro e p
    simpa only [Catalog.tapeSurvives, Set.ofPred_true] using
      (MeasurableSet.univ : MeasurableSet (univ : Set (ℝ × C.PrivateTape 0 e p)))
  | succ n ih =>
    intro e p
    change MeasurableSet {x : ℝ × C.PrivateTape (n+1) e p |
      ∀ a : C.privateOffers e p, ¬ ((x.2 a).1 ∈ Ioc 0 x.1 ∧
        C.tapeSurvives n (C.left e a.1) (some a.1) (x.2 a).1 (x.2 a).2.1 ∧
        C.tapeSurvives n (C.right e a.1) (some a.1) (x.2 a).1 (x.2 a).2.2)}
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro a
    have hm : Measurable (fun x : ℝ × C.PrivateTape (n+1) e p => x.2 a) :=
      (measurable_pi_apply a).comp measurable_snd
    have hclk : Measurable (fun x : ℝ × C.PrivateTape (n+1) e p => (x.2 a).1) :=
      measurable_fst.comp hm
    change MeasurableSet ({x : ℝ × C.PrivateTape (n+1) e p |
      (x.2 a).1 ∈ Ioc 0 x.1 ∧
        C.tapeSurvives n (C.left e a.1) (some a.1) (x.2 a).1 (x.2 a).2.1 ∧
        C.tapeSurvives n (C.right e a.1) (some a.1) (x.2 a).1 (x.2 a).2.2}ᶜ)
    apply MeasurableSet.compl
    simp only [Set.mem_Ioc, Set.ofPred_and]
    refine ((measurableSet_lt (measurable_const (a := (0 : ℝ))) hclk).inter
      (measurableSet_le hclk measurable_fst)).inter ?_
    exact ((ih (C.left e a.1) (some a.1)).preimage
       (hclk.prodMk (measurable_fst.comp (measurable_snd.comp hm)))).inter
       ((ih (C.right e a.1) (some a.1)).preimage
       (hclk.prodMk (measurable_snd.comp (measurable_snd.comp hm))))


noncomputable def Catalog.branchLaw (C : Catalog (E := E) (T := T))
    (n : ℕ) (e : E) (a : T) :
    Measure (ℝ × (C.PrivateTape n (C.left e a) (some a) ×
       C.PrivateTape n (C.right e a) (some a))) :=
  clockMeasure.prod ((C.privateTapeLaw n (C.left e a) (some a)).prod
    (C.privateTapeLaw n (C.right e a) (some a)))

instance Catalog.branchLaw_probability (C : Catalog (E := E) (T := T)) (n : ℕ) (e : E) (a : T) :
    IsProbabilityMeasure (C.branchLaw n e a) := by
  unfold Catalog.branchLaw
  infer_instance

def Catalog.childEvent (C : Catalog (E := E) (T := T)) (n : ℕ) (e : E) (a : T) :
    Set (ℝ × C.PrivateTape n e (some a)) :=
  {x | C.tapeSurvives n e (some a) x.1 x.2}

theorem branch_mass_of_child_masses (C : Catalog (E := E) (T := T))
    (n : ℕ) (e : E) (a : T) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hchild : ∀ b x, x ∈ Icc (0 : ℝ) 1 →
      (C.privateTapeLaw n b (some a)) (Prod.mk x ⁻¹' C.childEvent n b a) =
        ENNReal.ofReal (C.omit (C.depthHit n) b a x)) :
    (C.branchLaw n e a)
      (pairedEvent (C.childEvent n (C.left e a) a) (C.childEvent n (C.right e a) a) t) =
      ENNReal.ofReal (C.depthHit (n+1) e a t) := by
  unfold Catalog.branchLaw
  have hpair := paired_hit_mass clockMeasure
    (C.privateTapeLaw n (C.left e a) (some a)) (C.privateTapeLaw n (C.right e a) (some a))
    (C.childEvent n (C.left e a) a) (C.childEvent n (C.right e a) a) t
    (measurable_tape_survival C n (C.left e a) (some a))
    (measurable_tape_survival C n (C.right e a) (some a))
  rw [hpair]
  simp only [clockMeasure, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc_right ht.2)]
  dsimp [Catalog.depthHit]
  rw [intervalIntegral.integral_of_le ht.1]
  let f (x : ℝ) := C.omit (C.depthHit n) (C.left e a) a x *
    C.omit (C.depthHit n) (C.right e a) a x
  have hcont : Continuous f := (continuous_omit C _ (depthHit_continuous C n) _ _).mul
    (continuous_omit C _ (depthHit_continuous C n) _ _)
  have hi : Integrable f (volume.restrict (Ioc (0 : ℝ) t)) :=
    ((hcont.intervalIntegrable (0 : ℝ) t).1)
  have hpos : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) t)] f := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := t))] with x hx
    have hx' := (show x ∈ Icc (0 : ℝ) 1 from ⟨hx.1.le, hx.2.trans ht.2⟩)
    have hv (e : E) (a : T) := depthHit_bounds C n e a x hx'
    exact mul_nonneg (omit_bounds C _ x (fun e a => ⟨(hv e a).1, (hv e a).2.trans hx'.2⟩) _ _).1
      (omit_bounds C _ x (fun e a => ⟨(hv e a).1, (hv e a).2.trans hx'.2⟩) _ _).1
  change _ = ENNReal.ofReal (∫ x in Ioc (0 : ℝ) t, f x)
  rw [ofReal_integral_eq_lintegral_ofReal hi hpos]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := t))] with x hx
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.trans ht.2⟩
  rw [hchild _ x hx', hchild _ x hx']
  unfold f
  rw [ENNReal.ofReal_mul (omit_bounds C _ x
    (fun e a => ⟨(depthHit_bounds C n e a x hx').1, (depthHit_bounds C n e a x hx').2.trans hx'.2⟩) _ _).1]

theorem tape_survival_product (C : Catalog (E := E) (T := T)) (n : ℕ) :
    ∀ e p t, t ∈ Icc (0 : ℝ) 1 →
      (C.privateTapeLaw n e p) {x | C.tapeSurvives n e p t x} =
        ENNReal.ofReal (∏ a ∈ C.privateOffers e p, (1 - C.depthHit n e a t)) := by
  induction n with
  | zero =>
    intro e p t ht
    simp [Catalog.tapeSurvives, Catalog.depthHit]
  | succ n ih =>
    intro e p t ht
    let H := fun (a : C.privateOffers e p) =>
      pairedEvent (C.childEvent n (C.left e a.1) a.1) (C.childEvent n (C.right e a.1) a.1) t
    have hm (a : C.privateOffers e p) : MeasurableSet (H a) :=
      measurable_pairedEvent _ _ _ (measurable_tape_survival _ _ _ _) (measurable_tape_survival _ _ _ _)
    have hb (a : C.privateOffers e p) : C.branchLaw n e a.1 (H a) =
        ENNReal.ofReal (C.depthHit (n+1) e a.1 t) := by
      apply branch_mass_of_child_masses C _ _ _ t ht
      intro b x hx
      exact ih b (some a.1) x hx
    have hprod : (Measure.pi (fun a : C.privateOffers e p => C.branchLaw n e a.1))
        (univ.pi (fun a => (H a)ᶜ)) = ∏ a, (1 - C.branchLaw n e a.1 (H a)) :=
      private_all_fail _ _ hm
    have hrt (a : C.privateOffers e p) :
        1 - C.branchLaw n e a.1 (H a) = ENNReal.ofReal (1 - C.depthHit (n+1) e a.1 t) := by
      rw [ENNReal.ofReal_sub 1 (depthHit_bounds C _ _ _ _ ht).1, ENNReal.ofReal_one, hb]
    have hEvent : {x | C.tapeSurvives (n+1) e p t x} = univ.pi (fun a => (H a)ᶜ) := by
      ext x
      change C.tapeSurvives (n+1) e p t x ↔
        ∀ a ∈ (univ : Set (C.privateOffers e p)), x a ∈ (H a)ᶜ
      simp only [Set.mem_ofPred_eq, Set.mem_univ, true_implies,
        Set.mem_compl_iff, Catalog.tapeSurvives, H, pairedEvent, Catalog.childEvent]
      rfl
    rw [hEvent, Catalog.privateTapeLaw]
    change (Measure.pi (fun a : C.privateOffers e p => C.branchLaw n e a.1))
        (univ.pi (fun a => (H a)ᶜ)) = _
    rw [hprod]
    simp_rw [hrt]
    rw [← ENNReal.ofReal_prod_of_nonneg]
    · congr 1
      simpa using (Finset.prod_attach (C.privateOffers e p) (fun a => 1 - C.depthHit (n+1) e a t))
    · intro a ha
      exact sub_nonneg.mpr ((depthHit_bounds C _ _ _ _ ht).2.trans ht.2)

theorem tape_survival_omit (C : Catalog (E := E) (T := T))
    (n : ℕ) (e : E) (a : T) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (C.privateTapeLaw n e (some a)) {x | C.tapeSurvives n e (some a) t x} =
      ENNReal.ofReal (C.omit (C.depthHit n) e a t) :=
  tape_survival_product C n e (some a) t ht

theorem tape_survival_root (C : Catalog (E := E) (T := T))
    (n : ℕ) (e : E) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (C.privateTapeLaw n e none) {x | C.tapeSurvives n e none t x} =
      ENNReal.ofReal (C.survive (C.depthHit n) e t) :=
  tape_survival_product C n e none t ht


variable [Fintype E] [Fintype T]

theorem tape_survival_tendsto_cavity (C : Catalog (E := E) (T := T))
    (M : C(ClockWindow, (E × T) → ℝ)) (hM : Filter.Tendsto C.depthMap Filter.atTop (nhds M))
    (e : E) (p : Option T) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun n => (C.privateTapeLaw n e p) {x | C.tapeSurvives n e p t x})
      Filter.atTop (nhds (ENNReal.ofReal (∏ a ∈ C.privateOffers e p, (1 - extendMap M e a t)))) := by
  simp_rw [tape_survival_product C _ _ _ _ ht]
  apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
  generalize C.privateOffers e p = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact ((extendMap_is_limit C M hM e a ⟨t,ht⟩).const_sub 1).mul ih

end JSP960.BookPrivateCavity
