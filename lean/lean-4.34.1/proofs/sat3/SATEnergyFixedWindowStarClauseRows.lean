module

public import SATEnergyFixedWindowStarBasis
public import SATEnergyFixedWindowStarMap
@[expose] public section

/-! The three signs are hidden, fresh and independent of the entire
legal mark at the clause. Reorder the same variables, not just bits. -/
noncomputable section
open scoped Classical Topology ENNReal ProbabilityTheory
open Finset MeasureTheory ProbabilityTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal ER WindowTrace.FixedBank.Palm
set_option maxHeartbeats 650000
set_option Elab.async false

variable {m n d : ℕ} {Γ : SignedReports d}


def cKernelReal : Kernel cWorld MarkedTriple :=
  clauseLegalMeasure.comap tripleC (measurable_fst.comp unfold_c.measurable)
instance : IsMarkovKernel cKernelReal := by unfold cKernelReal; infer_instance
def jointC := groundC ⊗ₘ cKernelReal
def insideJoint (z : cWorld × MarkedTriple) := insideC z.1 z.2

theorem inside_m : Measurable insideJoint :=
  (((measurable_fst.comp unfold_c.measurable).comp measurable_fst).prodMk measurable_snd).prodMk
    ((measurable_snd.comp unfold_c.measurable).comp measurable_fst)

theorem inside_nat {F : (LiteralEdgeWorld × (Fin 3 → Bool)) → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z,F (insideJoint z) ∂jointC) =
      ∫⁻ w,F w ∂actualClauseSignedWordBase := by
  let J : clauseScape × MarkedTriple → (LiteralEdgeWorld × (Fin 3 → Bool)) := fun z=>((z.1.1,z.2),z.1.2)
  have hm : Measurable J :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst)
  let K : Kernel clauseScape MarkedTriple := clauseLegalMeasure.comap Prod.fst measurable_fst
  let G := fun p : clauseScape => ∫⁻ r,F (J (p,r)) ∂K p
  have hg : Measurable G := (hF.comp hm).lintegral_kernel_prod_right' (κ:=K)
  rw [jointC,Measure.lintegral_compProd (f:=fun z=>F (insideJoint z)) (hF.comp inside_m)]
  change (∫⁻ x,G (tripleC x,signC x) ∂groundC) = ∫⁻ w,F w ∂rootedClauseWarningLaw.prod signsC
  rw [unfold_c.lintegral_comp hg,lintegral_prod_symm' G hg,lintegral_prod_symm' F hF]
  refine lintegral_congr fun y=>?_
  rw [rootedClauseWarningLaw,Measure.lintegral_compProd (f:=fun p=>F (p,y))
    (hF.comp measurable_prodMk_right)]
  rfl

theorem inside_preserve : MeasurePreserving insideJoint jointC actualClauseSignedWordBase := by
  refine ⟨inside_m,?_⟩
  ext S hS
  have he := inside_nat (measurable_const.indicator hS :
    Measurable (S.indicator (fun _=>(1:ℝ≥0∞))))
  rw [Measure.map_apply inside_m hS,←setLIntegral_one,←lintegral_indicator (hS.preimage inside_m),
    ←setLIntegral_one (μ:=actualClauseSignedWordBase),←lintegral_indicator hS]
  exact he

theorem true_clause_charge (h : CountableFixed d Γ) :
    Integrable (fun x=>∫ r,paidWord Γ true clauseStamp (actualClauseSignedWord d (insideC x r)).2
      ∂clauseLegalMeasure (tripleC x)) groundC ∧
    starCharge Γ true clauseStamp = Boundary.density * ∫ x,
       ∫ r,paidWord Γ true clauseStamp (actualClauseSignedWord d (insideC x r)).2
          ∂clauseLegalMeasure (tripleC x) ∂groundC := by
  let a : cWorld × MarkedTriple → words d clauseStamp :=
    fun z=>(actualClauseSignedWord d (insideJoint z)).2
  have hm := (actualClauseSignedWord_measurable d).comp inside_m
  have hh := paid_layer (μ:=groundC) (K:=cKernelReal) h true clauseStamp
    (ENNReal.ofReal_pos.mpr Boundary.density_pos).ne' ENNReal.ofReal_ne_top (a:=a) hm
  rw [ENNReal.toReal_ofReal Boundary.density_pos.le] at hh
  apply hh
  intro F
  have hc (w) : wordTicket true (actualClauseSignedWord d w) = clauseStamp := rfl
  rw [wordRateClause]
  simp only [atTicket,hc,↓reduceIte]
  let _ : MeasurableSingletonClass (Written d) := countedReport_singleton
  have hF := (measurable_of_countable F).comp (actualClauseSignedWord_measurable d)
  refine congrArg (ENNReal.ofReal Boundary.density * ·) ?_
  exact (inside_nat hF).symm.trans (Measure.lintegral_compProd (hF.comp inside_m))

#print axioms true_clause_charge
end Response.SATModel.ReverseReport.Cavity
end
