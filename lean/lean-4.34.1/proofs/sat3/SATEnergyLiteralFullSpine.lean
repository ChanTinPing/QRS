module

public import SATEnergyLiteralSpineParameter
@[expose] public section

/-! Peel literal marked paths in the actual finite Poisson tree. The
test observes the original leaf and the ordered list of all off-path
environments; it can separately supply any deterministic replacement
leaf value. The physical order here is outermost-to-leaf. -/
set_option maxHeartbeats 950000
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory Response.ER Response.SAT
namespace Response.SATModel.EnergyBridge
open Response.SATModel

@[reducible] def LiteralOuterSpine : ℕ → Type
  | 0 => Unit
  | n+1 => SignedSlotEnvironment × LiteralOuterSpine n

@[instance_reducible] instance literalOuterSpine_measurable (n : ℕ) :
    MeasurableSpace (LiteralOuterSpine n) := by
  induction n with
  | zero => exact inferInstanceAs (MeasurableSpace Unit)
  | succ n ih =>
    letI : MeasurableSpace (LiteralOuterSpine n) := ih
    exact inferInstanceAs (MeasurableSpace (SignedSlotEnvironment×LiteralOuterSpine n))

def literalOuterSpineLaw : (n : ℕ) → Measure (LiteralOuterSpine n)
  | 0 => Measure.dirac ()
  | n+1 => (physicalSignedEnvironmentLaw Boundary.prior Boundary.rate).prod (literalOuterSpineLaw n)

instance physicalSignedEnvironment_finite (ρ : Law) (d : ℝ) :
    IsFiniteMeasure (physicalSignedEnvironmentLaw ρ d) := by
  unfold physicalSignedEnvironmentLaw
  exact Measure.smul_finite _ (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)

instance literalOuterSpineLaw_finite (n : ℕ) : IsFiniteMeasure (literalOuterSpineLaw n) := by
  induction n with
  | zero =>
    change IsFiniteMeasure (Measure.dirac ())
    infer_instance
  | succ n ih =>
    let _ : IsFiniteMeasure (literalOuterSpineLaw n) := ih
    change IsFiniteMeasure ((physicalSignedEnvironmentLaw Boundary.prior Boundary.rate).prod (literalOuterSpineLaw n))
    infer_instance

def literalSpineRead : (n : ℕ) → (UnitInterval×LiteralOuterSpine n→ℝ≥0∞) → FieldWindow n→ℝ≥0∞
  | 0,G,w => G (w,())
  | n+1,G,w => literalSignedSlotRead (windowField n)
    (fun p => literalSpineRead n (fun q => G (q.1,p.2,q.2)) p.1) w

theorem literalSpineRead_param_measurable (n : ℕ) {Z : Type} [MeasurableSpace Z]
    {G : Z×(UnitInterval×LiteralOuterSpine n)→ℝ≥0∞} (hG : Measurable G) :
    Measurable (fun p : Z×FieldWindow n => literalSpineRead n (fun q => G (p.1,q)) p.2) := by
  induction n generalizing Z with
  | zero =>
    change Measurable (fun p : Z×UnitInterval => G (p.1,p.2,()))
    exact hG.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  | succ n ih =>
    let E := SignedSlotEnvironment
    let W := FieldWindow n
    let L := LiteralOuterSpine n
    let F := fun q : (Z×E)×(UnitInterval×L) => G (q.1.1,q.2.1,q.1.2,q.2.2)
    have hF : Measurable F := hG.comp (measurable_fst.fst.prodMk
      (measurable_snd.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.snd)))
    have hI : Measurable (fun q : (Z×E)×W => literalSpineRead n (fun z => F (q.1,z)) q.2) := ih hF
    let R := fun q : Z×(W×E) => ((q.1,q.2.2),q.2.1)
    have hR : Measurable R := (measurable_fst.prodMk measurable_snd.snd).prodMk measurable_snd.fst
    let J := fun q : Z×(W×E) =>
      literalSpineRead n (fun l => G (q.1,l.1,q.2.2,l.2)) q.2.1
    have hJ : Measurable J := hI.comp hR
    change Measurable (fun p : Z×ArmPairOf W =>
      literalSignedSlotRead (windowField n) (fun q => J (p.1,q)) p.2)
    exact literalSignedSlot_param_measurable (windowField_meas n) hJ

theorem literalSpineRead_measurable (n : ℕ) {G : UnitInterval×LiteralOuterSpine n→ℝ≥0∞}
    (hG : Measurable G) : Measurable (literalSpineRead n G) := by
  let H := fun p : Unit×(UnitInterval×LiteralOuterSpine n) => G p.2
  have hH : Measurable H := hG.comp measurable_snd
  let F := fun p : Unit×FieldWindow n => literalSpineRead n (fun q => H (p.1,q)) p.2
  have hF : Measurable F := literalSpineRead_param_measurable n hH
  let e := fun w : FieldWindow n => ((),w)
  have he : Measurable e := measurable_const.prodMk measurable_id
  change Measurable (F ∘ e)
  exact hF.comp he

theorem actual_full_spine_read (n : ℕ) {G : UnitInterval×LiteralOuterSpine n→ℝ≥0∞}
    (hG : Measurable G) :
    (∫⁻ w,literalSpineRead n G w ∂(bareWindowLaw n).toMeasure) =
      ∫⁻ q,G q ∂Boundary.prior.toMeasure.prod (literalOuterSpineLaw n) := by
  induction n with
  | zero =>
    change (∫⁻ w : UnitInterval,G (w,()) ∂Boundary.prior.toMeasure)=
      ∫⁻ q,G q ∂Boundary.prior.toMeasure.prod (Measure.dirac ())
    rw [lintegral_prod _ hG.aemeasurable]
    exact lintegral_congr (fun x => (lintegral_dirac' () (hG.comp measurable_prodMk_left)).symm)
  | succ n ih =>
    let E := SignedSlotEnvironment
    let ν := physicalSignedEnvironmentLaw Boundary.prior Boundary.rate
    let M := (bareWindowLaw n).toMeasure
    let P := Boundary.prior.toMeasure
    let A := literalOuterSpineLaw n
    let F := fun q : E×(UnitInterval×LiteralOuterSpine n) => G (q.2.1,q.1,q.2.2)
    have hF : Measurable F := hG.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))
    let T := fun p : E×FieldWindow n => literalSpineRead n (fun q => F (p.1,q)) p.2
    have hT : Measurable T := literalSpineRead_param_measurable n hF
    let W := fun p : FieldWindow n×E => T p.swap
    have hW : Measurable W := hT.comp measurable_swap
    have hd := Boundary.rate_mem
    unfold Field.Rates Field.lo Field.lower at hd
    change (∫⁻ w,literalSignedSlotRead (windowField n) W w
        ∂(physicalChildArmPrior (bareWindowLaw n) Boundary.rate).toMeasure.prod
          (physicalChildArmPrior (bareWindowLaw n) Boundary.rate).toMeasure)=_
    rw [physical_signed_spine_step (bareWindowLaw n) (windowField_meas n) Boundary.prior
      (stationary_windowField_law n) (by linarith only [hd.1]) hW,lintegral_prod_symm' W hW]
    have he (z : E) : (∫⁻ w,W (w,z) ∂M) = ∫⁻ p,F (z,p) ∂P.prod A := by
      let Q := fun p : UnitInterval×LiteralOuterSpine n => F (z,p)
      have hm : Measurable Q := hF.comp measurable_prodMk_left
      exact ih hm
    have hL := lintegral_congr (μ:=ν) he
    change (∫⁻ z,∫⁻ w,W (w,z) ∂M ∂ν)=_
    rw [hL,← lintegral_prod F hF.aemeasurable]
    let e := fun p : E×(UnitInterval×LiteralOuterSpine n) => (p.2.1,p.1,p.2.2)
    have hE : MeasurePreserving e (ν.prod (P.prod A)) (P.prod (ν.prod A)) := by
      have h₁ := measurePreserving_prodAssoc ν P A
      have h₂ : MeasurePreserving (Prod.map (Prod.swap : E×UnitInterval→UnitInterval×E) id)
        ((ν.prod P).prod A) ((P.prod ν).prod A) :=
        Measure.measurePreserving_swap.prod (MeasurePreserving.id A)
      have h₃ := measurePreserving_prodAssoc P ν A
      exact h₃.comp (h₂.comp h₁.symm)
    change (∫⁻ q,G (e q) ∂ν.prod (P.prod A))=∫⁻ q,G q ∂P.prod (ν.prod A)
    exact hE.lintegral_comp hG

#print axioms literalSpineRead_param_measurable
#print axioms actual_full_spine_read
end Response.SATModel.EnergyBridge
