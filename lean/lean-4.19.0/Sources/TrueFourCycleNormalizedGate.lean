module

public import TrueFourCycleMarginalGateLaw
public import BookPrivateCavity
@[expose] public section

/-! Exact normalized single-gate identity, with only the private
denominator. The gate is disabled globally for the raw marginal,
and omitted only at its local root for the private profile. -/
namespace JSP960.TrueFourCycle
open TerminalInvariants RemovalProcess RemovalTerminalLaw MeasureTheory Filter Set
open JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance : BEq Edge := instBEqOfDecidableEq
local instance (P : Prop) : Decidable P := Classical.propDecidable P
local notation "U₁" => BookPrivateCavity.clockMeasure

local instance (S : Finset Offer) :
    IsProbabilityMeasure (PriorityClockLaw.clockMeasure U₁ : Measure (S → ℝ)) := by
  unfold PriorityClockLaw.clockMeasure
  infer_instance

theorem rawResourceMarginal_measurable_time (S : Finset Offer) (g : Graph) (e : Edge) :
    Measurable (rawResourceMarginal S g e) := by
  have hm : Measurable (fun z : ℝ × (S → ℝ) =>
      offSurvival S.toList (rosterClock S z.2) g e z.1) :=
    measurable_scan_two_lists S.toList (fun z : ℝ × (S → ℝ) => rosterClock S z.2)
      Prod.fst Prod.fst
      (fun u => (measurable_rosterClock S u).comp measurable_snd)
      measurable_fst measurable_fst (fun L _ => pind (e ∈ (scan g L).1))
  exact (hm.stronglyMeasurable.integral_prod_right'
    (ν := (PriorityClockLaw.clockMeasure U₁ : Measure (S → ℝ)))).measurable

private theorem scanBit_mean_abs_le_one {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {A : X → Prop}
    (h : Measurable (fun x => pind (A x))) : |∫ x, pind (A x) ∂μ| ≤ 1 := by
  refine abs_integral_le_integral_abs.trans ?_
  simpa using integral_mono (integrable_scan_bit μ h).abs (integrable_const (1:ℝ))
    (fun x => pind_abs_le_one (A x))

theorem rawResourceMarginal_abs_le_one (S : Finset Offer) (g : Graph) (e : Edge) (t : ℝ) :
    |rawResourceMarginal S g e t| ≤ 1 :=
  scanBit_mean_abs_le_one _ (measurable_offSurvival_array S g e t)

/-- This named real error is the integral of genuine mixed joint
survival minus the product of three genuine disabled marginals,
not a marginal on independent private arrays. -/
def mixedGateError (S : Finset Offer) (T : Offer) (g : Graph) (e b c : Edge) (t : ℝ) : ℝ :=
  ∫ s in Ioc 0 t, (rawGateMixedMean S T g e t s -
    rawResourceMarginal S g e t * (rawResourceMarginal S g b s * rawResourceMarginal S g c s))

private theorem mixedMean_abs_le_one (S : Finset Offer) (g : Graph) (T : Offer) (e : Edge)
    (t s : ℝ) :
    |rawGateMixedMean S T g e t s| ≤ 1 :=
  scanBit_mean_abs_le_one _ ((measurable_offMixedSurvival_joint S T g e t).comp
    (measurable_id.prodMk measurable_const))

private theorem rawGateMixedMean_measurable (S : Finset Offer) (g : Graph) (T : Offer)
    (e : Edge) (t : ℝ) : Measurable (rawGateMixedMean S T g e t) := by
  exact ((measurable_offMixedSurvival_joint S T g e t).stronglyMeasurable.integral_prod_left'
    (μ := (PriorityClockLaw.clockMeasure U₁ : Measure (S → ℝ)))).measurable

theorem actual_single_gate_connected_identity (S : Finset Offer) (T : Offer) (hT : T ∈ S)
    (g : Graph) (hg : g.Nodup) {e : Edge} (he : e ∈ T.edges) (b c : Edge) {t : ℝ} (ht : t ≤ 1) :
    let L := rawResourceMarginal (S.erase T) g
    L e t - rawResourceMarginal S g e t =
      L e t * (∫ s in Ioc 0 t, L b s * L c s) + mixedGateError (S.erase T) T g e b c t := by
  dsimp only
  let A := S.erase T
  let L := rawResourceMarginal A g
  let M := rawGateMixedMean A T g e t
  let C := Ioc (0:ℝ) t
  have hF : (volume : Measure ℝ) C ≠ ⊤ := by simp [C,Real.volume_Ioc]
  have hM : IntegrableOn M C volume :=
    Measure.integrableOn_of_bounded hF
      (rawGateMixedMean_measurable A g T e t).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun s => by rw [Real.norm_eq_abs]; exact mixedMean_abs_le_one A g T e t s))
  have hP : IntegrableOn (fun s => L b s * L c s) C volume :=
    Measure.integrableOn_of_bounded hF
      ((rawResourceMarginal_measurable_time A g b).mul
        (rawResourceMarginal_measurable_time A g c)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun s => by
        rw [Real.norm_eq_abs,abs_mul]
        exact (mul_le_mul (rawResourceMarginal_abs_le_one A g b s)
          (rawResourceMarginal_abs_le_one A g c s) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)))
  change L e t - rawResourceMarginal S g e t =
    L e t * (∫ s in C, L b s * L c s) +
      ∫ s in C, (M s - L e t * (L b s * L c s))
  rw [actual_single_gate_residual S T hT g hg he ht,
    integral_sub hM (hP.const_mul (L e t)),integral_const_mul]
  ring

/-- The normalized relation of the two genuinely different gate
operations. Writing J as the integral of the difference of the two
other-resource products avoids needing any denominator in a true
disabled marginal. -/
theorem actual_single_gate_normalized {E V : Type*} [DecidableEq V]
    (C : Catalog (E := E) (T := V)) (hit : E → V → ℝ → ℝ) (hp : C.pairedOnUnit hit)
    (ι : E → Edge) (e : E) (v : V) (hv : v ∈ C.offers e)
    (S : Finset Offer) (T : Offer) (hT : T ∈ S)
    (g : Graph) (hg : g.Nodup) (he : ι e ∈ T.edges)
    {t : ℝ} (ht : t ∈ Icc 0 1)
    (hm : C.survive hit e t ≠ 0) :
    let b := C.left e v
    let c := C.right e v
    let L (x : E) := rawResourceMarginal (S.erase T) g (ι x)
    let M (x : E) := C.omit hit x v
    let m := C.survive hit e t
    let Z := L e t / M e t - 1
    let z := rawResourceMarginal S g (ι e) t / m - 1
    let J := (∫ s in Ioc 0 t, L b s * L c s) - (∫ s in Ioc 0 t, M b s * M c s)
    Z - z = mixedGateError (S.erase T) T g (ι e) (ι b) (ι c) t / m +
      ((1 + Z) / (1 - hit e v t)) * J := by
  dsimp only
  let b := C.left e v
  let c := C.right e v
  let L (x : E) := rawResourceMarginal (S.erase T) g (ι x)
  let M (x : E) := C.omit hit x v
  let m := C.survive hit e t
  let r := rawResourceMarginal S g (ι e) t
  let I := hit e v t
  let K := ∫ s in Ioc 0 t, L b s * L c s
  let A := mixedGateError (S.erase T) T g (ι e) (ι b) (ι c) t
  have hP : I = ∫ s in Ioc 0 t, M b s * M c s := by
    rw [← intervalIntegral.integral_of_le ht.1]
    exact hp e v t ht
  have hC : L e t - r = L e t * K + A :=
    actual_single_gate_connected_identity S T hT g hg he (ι b) (ι c) ht.2
  have hFact : m = (1-I) * M e t := survive_eq_mul_omit C hit hv t
  have hNZ : (1-I) * M e t ≠ 0 := hFact ▸ hm
  change L e t / M e t - 1 - (r / m - 1) =
    A / m + ((1 + (L e t / M e t - 1)) / (1-I)) *
      (K - (∫ s in Ioc 0 t, M b s * M c s))
  have hAid : A = L e t - r - L e t * K := by linarith only [hC]
  rw [← hP,hFact,hAid]
  field_simp [(mul_ne_zero_iff.mp hNZ).1,(mul_ne_zero_iff.mp hNZ).2]
  ring

end
end JSP960.TrueFourCycle

