module

public import SATEnergyTrueEdgeReadFiltration
public import SATEnergyFullBareShapeDecoder
public import Mathlib.MeasureTheory.Function.FactorsThrough
@[expose] public section

/-!
The limiting edge-label filtration has exactly the conditioning strength
of the full latent bare halves and both actual warning bits. This is
AE equivalence under the genuine rooted edge law (not a pointwise
identification on arbitrary incoherent fields).
-/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Filter Set Function
namespace Response.SATModel.EnergyBridge

theorem condExp_same_of_read_left_inverse_ae
    {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) [IsFiniteMeasure μ] (small : Ω→X) (large : Ω→Y)
    (project : Y→X) (lift : X→Y) (hl : Measurable large)
    (hp : Measurable project) (hd : Measurable lift)
    (hS : small=project∘large) (hL : large=ᵐ[μ]lift∘small) (f : Ω→ℝ) :
    μ[f | (inferInstance : MeasurableSpace X).comap small] =ᵐ[μ]
      μ[f | (inferInstance : MeasurableSpace Y).comap large] := by
  let mS := (inferInstance : MeasurableSpace X).comap small
  let mL := (inferInstance : MeasurableSpace Y).comap large
  have hle : mS≤mL := by
    unfold mS mL
    rw [hS,← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hp.comap_le
  let H := μ[f | mL]
  have hH : Measurable[mL] H := stronglyMeasurable_condExp.measurable
  obtain ⟨g,hg,he⟩ := hH.exists_eq_measurable_comp
  have hs : @Measurable Ω X mS (inferInstance : MeasurableSpace X) small :=
    Measurable.of_comap_le le_rfl
  have hA : AEStronglyMeasurable[mS] H μ := by
    refine ⟨g∘lift∘small,(hg.comp (hd.comp hs)).stronglyMeasurable,?_⟩
    filter_upwards [hL] with x hx
    exact (congrFun he x).trans (congrArg g hx)
  exact (condExp_condExp_of_le hle hl.comap_le).symm.trans
    (condExp_of_aestronglyMeasurable' (hle.trans hl.comap_le) hA integrable_condExp)

def literalEdgeFullPublic (w : LiteralEdgeWorld) : BareTriple × (Bool×Bool) :=
  (w.1,literalEdgeBits w)

theorem literalEdgeFullPublic_measurable : Measurable literalEdgeFullPublic :=
  measurable_fst.prodMk literalEdgeBits_measurable

def literalEdgeEntireReport (w : LiteralEdgeWorld) : (n : ℕ)→LiteralEdgeReport n :=
  fun n => literalEdgeReport n w

def projectEntireEdgeReport (b : BareTriple × (Bool×Bool)) : (n : ℕ)→LiteralEdgeReport n :=
  fun _n => (fun j=>(literalBareStream b.1.1 j.val,literalBareStream b.1.2.1 j.val,
    literalBareStream b.1.2.2 j.val),b.2)

theorem projectEntireEdgeReport_measurable : Measurable projectEntireEdgeReport := by
  apply Measurable.of_eval
  intro n
  refine (Measurable.of_eval (fun j : Fin (n+1) => ?_)).prodMk measurable_snd
  let g : WholeHalf→BareShape j.val :=
    fun x=>literalBareStream x j.val
  have hg : Measurable g := (measurable_pi_apply j.val).comp literalBareStream_measurable
  exact (hg.comp (measurable_fst.comp measurable_fst)).prodMk
    ((hg.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
      (hg.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))))

def captureEntireLevel (r : (n : ℕ)→LiteralEdgeReport n) (n : ℕ) : BareEdgeLevel n :=
  (r n).1 (Fin.last n)
theorem captureEntireLevel_measurable (n : ℕ) : Measurable (fun r=>captureEntireLevel r n) :=
  (measurable_pi_apply (Fin.last n)).comp (measurable_fst.comp (measurable_pi_apply n))

def liftEntireEdgeReport (g : BareShapeStream→WholeHalf) (r : (n : ℕ)→LiteralEdgeReport n) :
    BareTriple × (Bool×Bool) :=
  ((g (fun n=>(captureEntireLevel r n).1),
   g (fun n=>(captureEntireLevel r n).2.1),
   g (fun n=>(captureEntireLevel r n).2.2)),(r 0).2)

theorem liftEntireEdgeReport_measurable {g : BareShapeStream→WholeHalf} (hg : Measurable g) :
    Measurable (liftEntireEdgeReport g) :=
  ((hg.comp (Measurable.of_eval (fun n=>measurable_fst.comp (captureEntireLevel_measurable n)))).prodMk
    ((hg.comp (Measurable.of_eval (fun n=>measurable_fst.comp (measurable_snd.comp (captureEntireLevel_measurable n))))).prodMk
     (hg.comp (Measurable.of_eval (fun n=>measurable_snd.comp (measurable_snd.comp (captureEntireLevel_measurable n))))))).prodMk
      (measurable_snd.comp (measurable_pi_apply 0))

theorem liftEntireEdgeReport_ae {g : BareShapeStream→WholeHalf} (hg : Measurable g)
    (hG : ∀ᵐ p ∂wholeBareLaw,g (literalBareStream p)=p) :
    literalEdgeFullPublic=ᵐ[rootedClauseWarningLaw]liftEntireEdgeReport g∘literalEdgeEntireReport := by
  let test : WholeHalf→Prop := fun p=>g (literalBareStream p)=p
  have hMe : MeasurableSet {p | test p} := measurableSet_eq_fun (hg.comp literalBareStream_measurable) measurable_id
  have hPair : ∀ᵐ a ∂wholeBareLaw.prod wholeBareLaw,test a.1 ∧ test a.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hG).and (Measure.quasiMeasurePreserving_snd.ae hG)
  have hTriple : ∀ᵐ a ∂clauseBareLaw,test a.1 ∧ test a.2.1 ∧ test a.2.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hG).and (Measure.quasiMeasurePreserving_snd.ae hPair)
  have hM : MeasurableSet {a : BareTriple | test a.1 ∧ test a.2.1 ∧ test a.2.2} :=
    (hMe.preimage measurable_fst).inter
      ((hMe.preimage (measurable_fst.comp measurable_snd)).inter
        (hMe.preimage (measurable_snd.comp measurable_snd)))
  rw [← rootedClauseBare_preserved] at hTriple
  filter_upwards [(ae_map_iff measurable_fst.aemeasurable hM).mp hTriple] with w hw
  exact Prod.ext (Prod.ext hw.1.symm (Prod.ext hw.2.1.symm hw.2.2.symm)) rfl

theorem literalEdgeReport_tendsto_actual_full_public (f : LiteralEdgeWorld→ℝ)
    (hf : Integrable f rootedClauseWarningLaw) (hu : ∀ w,‖f w‖≤1) :
    Tendsto (fun n => eLpNorm ((fun w=>finiteReadMean rootedClauseWarningLaw (literalEdgeReport n) f
      (literalEdgeReport n w))-rootedClauseWarningLaw[f |
        (inferInstance : MeasurableSpace (BareTriple × (Bool×Bool))).comap literalEdgeFullPublic])
      1 rootedClauseWarningLaw) atTop (𝓝 0) := by
  obtain ⟨g,hg,hG⟩ := actual_whole_bare_shape_decoder
  let : IsProbabilityMeasure rootedClauseWarningLaw := ⟨by
    have h := congrArg (fun μ : Measure BareTriple => μ Set.univ) rootedClauseBare_preserved
    rw [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ] at h
    exact h.trans (show clauseBareLaw Set.univ=1 from measure_univ)⟩
  have hEq := condExp_same_of_read_left_inverse_ae rootedClauseWarningLaw literalEdgeEntireReport literalEdgeFullPublic
    projectEntireEdgeReport (liftEntireEdgeReport g) literalEdgeFullPublic_measurable
    projectEntireEdgeReport_measurable (liftEntireEdgeReport_measurable hg) rfl (liftEntireEdgeReport_ae hg hG) f
  refine (literalEdgeReport_L1 f hf hu).congr (fun n=>eLpNorm_congr_ae ?_)
  exact Filter.EventuallyEq.rfl.sub hEq

#print axioms condExp_same_of_read_left_inverse_ae
#print axioms literalEdgeReport_tendsto_actual_full_public
end Response.SATModel.EnergyBridge
