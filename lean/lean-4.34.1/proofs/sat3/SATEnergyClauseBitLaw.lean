module

public import SATEnergyVariableBitLaw
@[expose] public section
noncomputable section
open scoped Classical Topology ENNReal ProbabilityTheory
open Finset MeasureTheory ProbabilityTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal ER WindowTrace.FixedBank.Palm
set_option maxHeartbeats 650000

variable {m n d : ℕ} {K : Arms d} {ν κ : SAT.ChannelLaw}


abbrev clauseScape := BareTriple × (Fin 3 → Bool)
def groundC : Measure cWorld := Measure.pi (fun _ => Vground)
def signsC := Measure.pi (fun _ : Fin 3=>probeMeasure fairBitLaw)
def tripleC (x : cWorld) : BareTriple := ((x 0).1,(x 1).1,(x 2).1)
def signC (x : cWorld) := fun k => (x k).2
def insideC (x : cWorld) (r : MarkedTriple) : LiteralEdgeWorld × (Fin 3 → Bool) :=
  ((tripleC x,r),signC x)

instance : IsProbabilityMeasure signsC := by unfold signsC;infer_instance
local instance : IsProbabilityMeasure Vground := by unfold Vground;infer_instance
instance : IsProbabilityMeasure groundC := by unfold groundC;infer_instance

theorem unfold_c :
    MeasurePreserving (fun x => (tripleC x,signC x)) groundC (clauseBareLaw.prod signsC) := by
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => wholeBareLaw) 0
  have g := measurePreserving_piFinTwo (fun _ : Fin 2 => wholeBareLaw)
  have hs := measurePreserving_arrowProdEquivProdArrow WholeHalf Bool (Fin 3)
    (fun _=>wholeBareLaw) (fun _=>probeMeasure fairBitLaw)
  exact ((((MeasurePreserving.id wholeBareLaw).prod g).comp h).prod (MeasurePreserving.id signsC)).comp hs

def rowC (r : MarkedTriple) := ![rootWarning r.1,rootWarning r.2.1,rootWarning r.2.2]

theorem rowC_meas : Measurable rowC := by
  apply Measurable.of_eval
  intro j
  fin_cases j
  · exact rootWarning_measurable.comp measurable_fst
  · exact rootWarning_measurable.comp measurable_snd.fst
  · exact rootWarning_measurable.comp measurable_snd.snd

theorem rowC_fibre (i : Fin 3 → Bool) : rowC ⁻¹' {i} =
    variableBitEvent (i 0) ×ˢ (variableBitEvent (i 1) ×ˢ variableBitEvent (i 2)) := by
  ext r
  change rowC r = i ↔ rootWarning r.1 = i 0 ∧ rootWarning r.2.1 = i 1 ∧ rootWarning r.2.2 = i 2
  constructor
  · exact fun h => ⟨congrFun h 0,congrFun h 1,congrFun h 2⟩
  · rintro ⟨a,b,c⟩
    funext j
    fin_cases j
    · exact a
    · exact b
    · exact c

theorem c_actual :
    ∀ᵐ x ∂groundC,∀ i,
      (clauseLegalMeasure (tripleC x)).real (rowC ⁻¹' {i}) = cMass x i := by
  have hpush : MeasurePreserving tripleC groundC clauseBareLaw :=
    (measurePreserving_fst (μ:=clauseBareLaw) (ν:=signsC)).comp unfold_c
  have hgood : ∀ᵐ x ∂groundC, ∀ j,
      halfFullKernel (x j).1 (rootWarning ⁻¹' {true}) = ENNReal.ofReal ((x j).1 0).val :=
    ae_all_iff.mpr fun j => (measurePreserving_eval (μ:=fun _ : Fin 3 => Vground) j).quasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_fst.ae halfFullKernel_root_mass)
  filter_upwards [hpush.quasiMeasurePreserving.ae clauseLegalMeasure_actual,hgood] with x hx hy
  let q := tripleC x
  let den := ENNReal.ofReal (1-(q.1 0).val*(q.2.1 0).val*(q.2.2 0).val)
  refine filtered_mass rowC rowC_meas cMask (Vprior ∘ x) (c:=den.toReal⁻¹) fun i => ?_
  rw [measureReal_def,hx _ ((measurableSet_singleton _).preimage rowC_meas),
    ENNReal.toReal_div,div_eq_inv_mul]
  apply congrArg (den.toReal⁻¹ * ·)
  have legal (r) (hr : r ∈ rowC ⁻¹' {i}) : r ∈ allFalseMarks ↔ ∀ k,i k=true := by
    rw [←show rowC r = i from hr]
    change (rootWarning r.1=true ∧ rootWarning r.2.1=true ∧ rootWarning r.2.2=true) ↔ _
    constructor
    · rintro ⟨a,b,c⟩ j
      fin_cases j
      · exact a
      · exact b
      · exact c
    · exact fun h => ⟨h 0,h 1,h 2⟩
  unfold cMask
  split
  next h =>
    rw [Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_left.mpr
      (fun r hr (hs : r ∈ allFalseMarksᶜ) => hs ((legal r hr).mpr h))),measure_empty,ENNReal.toReal_zero,zero_mul]
  next h =>
    rw [Set.inter_eq_left.mpr (fun r hr => (show r ∈ allFalseMarksᶜ from fun h' => h ((legal r hr).mp h'))),rowC_fibre,one_mul]
    rw [rawClauseKernel, Kernel.parallelComp_apply, Kernel.parallelComp_apply]
    change ((halfFullKernel (x 0).1 |>.prod ((halfFullKernel (x 1).1).prod (halfFullKernel (x 2).1))) _).toReal = _
    rw [Measure.prod_prod,Measure.prod_prod,rawHalf_given_bit _ (hy 0),rawHalf_given_bit _ (hy 1),
      rawHalf_given_bit _ (hy 2),ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (bitMass_mem ((x 0).1 0).property _).1,
      ENNReal.toReal_ofReal (bitMass_mem ((x 1).1 0).property _).1,
      ENNReal.toReal_ofReal (bitMass_mem ((x 2).1 0).property _).1,Trial.weights,Fin.prod_univ_three]
    rw [mul_assoc];rfl

#print axioms c_actual
end Response.SATModel.ReverseReport.Cavity
