module

public import Response.SAT.Gate
@[expose] public section
open MeasureTheory
noncomputable section
namespace Response.SAT.Frame
open ER (UnitInterval)

/-- Group the two baseline arms together, and the two independent extra lists together. -/
theorem sort_laws (p q r s : Measure UnitInterval)
    [SFinite p] [SFinite q] [SFinite r] [SFinite s] :
    MeasurePreserving (fun z : Input × Input => ((z.2.1,z.1.1),(z.2.2,z.1.2)))
      ((r.prod s).prod (p.prod q)) ((p.prod r).prod (q.prod s)) := by
  have inner := (measurePreserving_prodAssoc p s q).comp
    (((Measure.measurePreserving_swap (μ := s) (ν := p)).prod
      (MeasurePreserving.id q)).comp
      ((measurePreserving_prodAssoc s p q).symm _))
  exact ((Measure.measurePreserving_swap.prod Measure.measurePreserving_swap).comp
    (((measurePreserving_prodAssoc r p (s.prod q)).symm _).comp
      (((MeasurePreserving.id r).prod inner).comp (measurePreserving_prodAssoc r s (p.prod q)))))

theorem density_product (p q : Measure Input) [SFinite q] {u v : Input → ℝ}
    (hu : Measurable u) (hv : Measurable v) (h : ∀ x, 0 ≤ u x) :
    (byWeight p u).prod (byWeight q v) =
      byWeight (p.prod q) (fun z => u z.1 * v z.2) := by
  unfold byWeight
  rw [prod_withDensity hu.ennreal_ofReal hv.ennreal_ofReal]
  simp only [ENNReal.ofReal_mul (h _)]

def armCharge (u v : Input → ℝ) (f : Input → ℝ) (m : Input → UnitInterval)
    (z : Input × Input) := (u z.1 * v z.2) * f (m z.1,m z.2)

theorem charge_map (p q : Measure Input) [SFinite q] {u v : Input → ℝ}
    [SFinite (byWeight p u)] [SFinite (byWeight q v)]
    (hu : Measurable u) (hv : Measurable v) (hu' : ∀ x, 0 ≤ u x) (hv' : ∀ x, 0 ≤ v x)
    {m : Input → UnitInterval} (hm : Measurable m) {f : Input → ℝ} (hf : Measurable f) :
    let μ := ((byWeight p u).map m).prod ((byWeight q v).map m)
    (Integrable f μ ↔ Integrable (armCharge u v f m) (p.prod q)) ∧
    (∫ z, f z ∂μ) = ∫ z, armCharge u v f m z ∂p.prod q := by
  have hw : Measurable (fun z : Input × Input => u z.1*v z.2) := by fun_prop
  have hw' (z : Input × Input) : 0 ≤ u z.1*v z.2 := mul_nonneg (hu' _) (hv' _)
  dsimp only
  rw [Measure.map_prod_map _ _ hm hm, density_product p q hu hv hu',
    integrable_map_measure hf.aestronglyMeasurable (hm.prodMap hm).aemeasurable,
    integral_map (hm.prodMap hm).aemeasurable hf.aestronglyMeasurable, weighted _ hw hw']
  refine ⟨?_,rfl⟩
  unfold byWeight
  rw [integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hw' _),smul_eq_mul]
  rfl

def baseline (x : Input) := x.1.val * Real.sqrt x.2.val

theorem baseline_m : Measurable baseline := by unfold baseline; fun_prop

theorem baseline_nn (x : Input) : 0 ≤ baseline x :=
  mul_nonneg x.1.property.1 (Real.sqrt_nonneg _)

def footprint (P : Measure Input) (u : Input → ℝ) (m : Input → UnitInterval) :=
   (byWeight P u).map m

def panelCost (P : Measure UnitInterval) (f : Input → ℝ) (z : Input) :=
  ∫ a, baseline (a.1,z.1) * baseline (a.2,z.2) *
       f (mult a.1 z.1,mult a.2 z.2) ∂P.prod P

/-- Two one-arm measure identities imply the full two-arm cost transfer.
No integrability of f against the *unweighted* prior is required. -/
theorem group_charge (M : ChannelLaw) (P R S : Measure UnitInterval)
    [IsFiniteMeasure P] [IsFiniteMeasure R] [IsFiniteMeasure S]
    {u v : Input → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hu' : ∀ x, 0 ≤ u x) (hv' : ∀ x, 0 ≤ v x)
    (hl : footprint M.toMeasure u Prod.fst =
      footprint (P.prod R) baseline (Function.uncurry mult))
    (hr : footprint M.toMeasure v Prod.fst =
      footprint (P.prod S) baseline (Function.uncurry mult))
    {f : Input → ℝ} (hf : Measurable f)
    (hi : Integrable (armCharge u v f Prod.fst) (coupled M M)) :
    Integrable (panelCost P f) (R.prod S) ∧
    (∫ z, armCharge u v f Prod.fst z ∂coupled M M) = ∫ z, panelCost P f z ∂R.prod S := by
  have fin (μ : Measure Input) [IsFiniteMeasure μ] {w : Input → ℝ} (hw : Continuous w) :
      IsFiniteMeasure (byWeight μ w) := isFiniteMeasure_withDensity_ofReal (compact_int hw).2
  have := fin M.toMeasure hu
  have := fin M.toMeasure hv
  have hb : Continuous baseline := by unfold baseline; fun_prop
  have := fin (P.prod R) hb
  have := fin (P.prod S) hb
  obtain ⟨hc,he⟩ := charge_map M.toMeasure M.toMeasure hu.measurable hv.measurable
    hu' hv' measurable_fst hf
  obtain ⟨hb',he'⟩ := charge_map (P.prod R) (P.prod S) baseline_m baseline_m
    baseline_nn baseline_nn mult_cont.measurable hf
  unfold footprint at hl hr
  rw [hl,hr] at hc he
  let φ := armCharge baseline baseline f (Function.uncurry mult)
  have hc' : Integrable φ ((P.prod R).prod (P.prod S)) := hb'.mp (hc.mpr hi)
  have hs := sort_laws P P R S
  have ha := (hs.integrable_comp hc'.1).mpr hc'
  refine ⟨ha.integral_prod_left,?_⟩
  rw [coupled,← he,he']
  change (∫ z, φ z ∂(P.prod R).prod (P.prod S)) = _
  have hb'' := hc'.1
  rw [← hs.map_eq] at hb'' ⊢
  rw [integral_map hs.measurable.aemeasurable hb'']
  exact integral_prod _ ha

/-- The two ways of using exactly one nonempty list are priced at the same argument.
This does not normalize the extra law, so also works when its mass vanishes. -/
theorem shared_extra {T : Measure UnitInterval} [IsFiniteMeasure T] (e : UnitInterval)
    {f g : Input → ℝ} {x y : ℝ} (hl : ∀ᵐ z ∂T, 0 < z.val)
    (ha : Integrable f (T.prod (Measure.dirac e)))
    (hb : Integrable g ((Measure.dirac e).prod T)) (hc : Integrable g (T.prod T))
    (hx : ∀ z : UnitInterval, 0 < z.val → f (z,e) + g (e,z) ≤ x)
    (hy : ∀ z : Input, 0 < z.1.val → 0 < z.2.val → g z ≤ y) :
    (∫ z, f z ∂T.prod (Measure.dirac e)) + (∫ z, g z ∂(Measure.dirac e).prod T) +
    (∫ z, g z ∂T.prod T) ≤ T.real Set.univ*x + (T.real Set.univ)^2*y := by
  apply add_le_add
  · rw [integral_prod _ ha,integral_prod_symm _ hb,
      ← integral_add ha.integral_prod_left hb.integral_prod_right]
    apply le_trans (b := ∫ _z, x ∂T) _ (by simp [integral_const,smul_eq_mul])
    apply integral_mono_ae (ha.integral_prod_left.add hb.integral_prod_right) (integrable_const _)
    filter_upwards [hl] with z hz
    simpa only [integral_dirac, Pi.add_apply] using hx z hz
  apply le_trans (b := ∫ _z, y ∂T.prod T)
  · apply integral_mono_ae hc (integrable_const _)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hl,
      Measure.quasiMeasurePreserving_snd.ae hl] with z h₁ h₂
    exact hy z h₁ h₂
  rw [integral_const,← Set.univ_prod_univ,measureReal_prod_prod,smul_eq_mul,← sq]
end Response.SAT.Frame
#print axioms Response.SAT.Frame.group_charge
#print axioms Response.SAT.Frame.shared_extra
