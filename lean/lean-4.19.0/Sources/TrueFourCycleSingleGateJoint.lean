module

public import TrueFourCycleSingleGateIntegral
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section

/-! Measurable true chronological scan bits and the exact independent
gate-clock formula.  This uses the original finite list of offers;
the clock signatures do not replace the physical scan. -/
namespace JSP960.TrueFourCycle
open TerminalInvariants RemovalProcess RemovalTerminalLaw MeasureTheory Filter Set
noncomputable section
local instance : BEq Edge := instBEqOfDecidableEq
local instance : DecidableEq Offer := Classical.decEq _
local instance (P : Prop) : Decidable P := Classical.propDecidable P

private abbrev OfList (L : List Offer) := {u : Offer // u ∈ L}

private abbrev ScanSignature (L : List Offer) :=
  (OfList L → Bool) × (OfList L → Bool) × (OfList L → OfList L → Bool)

private def decodeScan (L : List Offer) (x : ScanSignature L) :
    List Offer × List Offer :=
  let r := (L.attach.filter x.1).mergeSort x.2.2
  (r.map Subtype.val, (r.filter x.2.1).map Subtype.val)

private def scanSignature (L : List Offer) (clock : Offer → ℝ) (t s : ℝ) :
    ScanSignature L :=
  (fun u => decide (clock u ≤ t), fun u => decide (clock u < s),
    fun u v => decide (clock u ≤ clock v))

private theorem decode_scan (L : List Offer) (clock : Offer → ℝ) (t s : ℝ) :
    decodeScan L (scanSignature L clock t s) =
      (openedOrder L clock t, beforeClock clock (openedOrder L clock t) s) := by
  have commute (A : List (OfList L)) (P : Offer → Bool) :
      (A.filter fun u : OfList L => P u.val).map Subtype.val =
        (A.map Subtype.val).filter P :=
    (List.filter_map (f := Subtype.val) (p := P) (l := A)).symm
  let r := (L.attach.filter fun u : OfList L => decide (clock u.val ≤ t)).mergeSort
      (fun u v : OfList L => decide (clock u.val ≤ clock v.val))
  have h₁ : r.map Subtype.val = openedOrder L clock t := by
    unfold r openedOrder
    rw [List.map_mergeSort (s := fun u v => decide (clock u ≤ clock v))
      (fun _ _ _ _ => rfl)]
    rw [commute _ (fun u => decide (clock u ≤ t)),List.attach_map_subtype_val]
  change (r.map Subtype.val,
    (r.filter fun u : OfList L => decide (clock u.val < s)).map Subtype.val) = _
  rw [commute r (fun u => decide (clock u < s)),h₁]
  rfl

private theorem scanSignature_measurable {Ω : Type*} [MeasurableSpace Ω]
    (L : List Offer) (clock : Ω → Offer → ℝ) (t s : Ω → ℝ)
    (hc : ∀ u, Measurable (fun x => clock x u))
    (ht : Measurable t) (hs : Measurable s) :
    Measurable (fun x => scanSignature L (clock x) (t x) (s x)) := by
  refine Measurable.prodMk (Measurable.of_eval (fun i => ?_))
    (Measurable.prodMk (Measurable.of_eval (fun i => ?_))
      (Measurable.of_eval (fun i => Measurable.of_eval (fun j => ?_))))
  · apply measurable_to_bool
    simpa [Set.preimage] using measurableSet_le (hc i) ht
  · apply measurable_to_bool
    simpa [Set.preimage] using measurableSet_lt (hc i) hs
  · apply measurable_to_bool
    simpa [Set.preimage] using measurableSet_le (hc i) (hc j)

/-- A finite-list readout of the full scan and its strict-time prefix is
measurable jointly in every clock and both evaluation times, including
inputs with ties (with the actual stable sorting convention). -/
theorem measurable_scan_two_lists {Ω : Type*} [MeasurableSpace Ω]
    (L : List Offer) (clock : Ω → Offer → ℝ) (t s : Ω → ℝ)
    (hc : ∀ u, Measurable (fun x => clock x u))
    (ht : Measurable t) (hs : Measurable s)
    (f : List Offer → List Offer → ℝ) :
    Measurable (fun x => f (openedOrder L (clock x) (t x))
      (beforeClock (clock x) (openedOrder L (clock x) (t x)) (s x))) := by
  let : Fintype (OfList L) := Fintype.ofFinset (p := {u : Offer | u ∈ L}) L.toFinset (by
    intro u
    change u ∈ L.toFinset ↔ u ∈ L
    exact List.mem_toFinset)
  let F (x : ScanSignature L) := f (decodeScan L x).1 (decodeScan L x).2
  have hF : Measurable F := measurable_of_countable F
  have h := hF.comp (scanSignature_measurable L clock t s hc ht hs)
  simpa only [Function.comp_def,F,decode_scan] using h

def rosterClock (S : Finset Offer) (x : S → ℝ) (u : Offer) : ℝ :=
  if h : u ∈ S then x ⟨u,h⟩ else 0

theorem measurable_rosterClock (S : Finset Offer) (u : Offer) :
    Measurable (fun x : S → ℝ => rosterClock S x u) := by
  by_cases h : u ∈ S
  · simpa only [rosterClock,dite_eq_left h] using (measurable_pi_apply (⟨u,h⟩ : S))
  · simpa only [rosterClock,dite_eq_right h] using
      (measurable_const : Measurable fun _ : S → ℝ => (0:ℝ))

theorem measurable_onSurvival_joint (S : Finset Offer) (T : Offer)
    (g : Graph) (e : Edge) (t : ℝ) :
    Measurable (fun z : (S → ℝ) × ℝ => onSurvival S.toList (rosterClock S z.1) T g e t z.2) := by
  have hc (u : Offer) :
      Measurable (fun z : (S → ℝ) × ℝ => gateClock (rosterClock S z.1) T z.2 u) := by
    by_cases h : u = T
    · simpa only [gateClock,h,ite_true] using
        (measurable_snd : Measurable fun z : (S → ℝ) × ℝ => z.2)
    · simpa only [gateClock,h,ite_false,Function.comp_def] using (measurable_rosterClock S u).comp measurable_fst
  exact measurable_scan_two_lists (T :: S.toList)
    (fun z : (S → ℝ) × ℝ => gateClock (rosterClock S z.1) T z.2)
    (fun _ => t) (fun _ => t) hc measurable_const measurable_const
    (fun L _ => pind (e ∈ (scan g L).1))

theorem measurable_offMixedSurvival_joint (S : Finset Offer) (T : Offer)
    (g : Graph) (e : Edge) (t : ℝ) :
    Measurable (fun z : (S → ℝ) × ℝ => offMixedSurvival S.toList (rosterClock S z.1) T g e t z.2) := by
  exact measurable_scan_two_lists S.toList (fun z : (S → ℝ) × ℝ => rosterClock S z.1)
    (fun _ => t) (fun z => z.2) (fun u => (measurable_rosterClock S u).comp measurable_fst)
    measurable_const measurable_snd
    (fun L past => pind (e ∈ (scan g L).1 ∧ Eligible (scan g past).1 T))

theorem measurable_offSurvival_array (S : Finset Offer)
    (g : Graph) (e : Edge) (t : ℝ) :
    Measurable (fun x : S → ℝ => offSurvival S.toList (rosterClock S x) g e t) := by
  exact measurable_scan_two_lists S.toList (rosterClock S)
    (fun _ => t) (fun _ => t) (measurable_rosterClock S)
    measurable_const measurable_const (fun L _ => pind (e ∈ (scan g L).1))

theorem pind_abs_le_one (P : Prop) : |pind P| ≤ 1 := by
  by_cases h : P <;> norm_num [pind,h]

theorem integrable_scan_bit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {B : Ω → Prop}
    (h : Measurable (fun x => pind (B x))) : Integrable (fun x => pind (B x)) μ := by
  apply Integrable.mono' (integrable_const (1:ℝ)) h.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact pind_abs_le_one (B x)

local notation "U₁" => BookPrivateCavity.clockMeasure

/-- Full probability form of the one-gate identity. All nongate raw
clocks are iid on the physical offer set `S`; the gate is one additional
independent clock. The integrand on the right is measured under the same
ordinary array in all three survival tests. -/
theorem uniform_gate_joint
    (S : Finset Offer) (T : Offer) (hT : T ∉ S)
    (g : Graph) (hg : g.Nodup) {e : Edge} (he : e ∈ T.edges)
    {t : ℝ} (ht : t ≤ 1) :
    let μ : Measure (S → ℝ) := PriorityClockLaw.clockMeasure U₁
    (∫ x, offSurvival S.toList (rosterClock S x) g e t ∂μ) -
      (∫ z, onSurvival S.toList (rosterClock S z.1) T g e t z.2 ∂(μ.prod U₁)) =
      ∫ s in Ioc 0 t, ∫ x, offMixedSurvival S.toList (rosterClock S x) T g e t s ∂μ := by
  dsimp only
  let μ : Measure (S → ℝ) := PriorityClockLaw.clockMeasure U₁
  let a (x : S → ℝ) := offSurvival S.toList (rosterClock S x) g e t
  let b (z : (S → ℝ) × ℝ) := onSurvival S.toList (rosterClock S z.1) T g e t z.2
  let c (z : (S → ℝ) × ℝ) := offMixedSurvival S.toList (rosterClock S z.1) T g e t z.2
  let ν := volume.restrict (Ioc (0:ℝ) t)
  let : NullSingletonClass U₁ := by unfold BookPrivateCavity.clockMeasure; infer_instance
  let : IsProbabilityMeasure μ := by unfold μ PriorityClockLaw.clockMeasure; infer_instance
  let : IsFiniteMeasure ν := by
    unfold ν
    apply isFiniteMeasure_restrict.mpr
    simp
  have ha : Integrable a μ := integrable_scan_bit μ (measurable_offSurvival_array S g e t)
  have hb : Integrable b (μ.prod U₁) :=
    integrable_scan_bit _ (measurable_onSurvival_joint S T g e t)
  have hc : Integrable c (μ.prod ν) :=
    integrable_scan_bit _ (measurable_offMixedSurvival_joint S T g e t)
  have hInj : ∀ᵐ x ∂μ, Function.Injective x := PriorityClockLaw.ae_injective U₁
  have hSect : ∀ᵐ (x : S → ℝ) ∂μ,
      a x - (∫ s, b (x,s) ∂U₁) = ∫ s, c (x,s) ∂ν := by
    filter_upwards [hInj] with x hx
    apply uniform_gate_section S.toList (rosterClock S x) T g hg
      (Finset.nodup_toList S) (by simpa using hT) _ he ht
    intro u hu v hv hh
    have hu' : u ∈ S := Finset.mem_toList.mp hu
    have hv' : v ∈ S := Finset.mem_toList.mp hv
    exact congrArg Subtype.val (hx (by simpa only [rosterClock,dite_eq_left hu',dite_eq_left hv'] using hh))
  change (∫ x, a x ∂μ) - (∫ z, b z ∂(μ.prod U₁)) = ∫ s, ∫ x, c (x,s) ∂μ ∂ν
  rw [integral_prod b hb, ← integral_sub ha hb.integral_prod_left,
    ← integral_prod_symm c hc]
  exact (integral_congr_ae hSect).trans (integral_prod c hc).symm

end
end JSP960.TrueFourCycle
