module

public import SATEnergyActualClauseWordPublicCarry
public import SATEnergyActualMarkedEdgeRoot
@[expose] public section

/-! Fixed bare clause and its original signs: the three own warning bits
are exactly the depth-zero native whole-word fibre, with each of the
three original addressed variable halves retained. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory ProbabilityTheory Filter Set
namespace Response.SATModel.EnergyBridge

def clauseLocalWarnings (r : MarkedTriple) : LiteralTriple Bool :=
  (rootWarning r.1,rootWarning r.2.1,rootWarning r.2.2)

theorem actualClauseDepthZero_eq_iff_localWarnings (p : BareTriple)
    (sgn : Fin 3→Bool) (r₁ r₂ : MarkedTriple) :
    actualClauseSignedWord 0 ((p,r₁),sgn)=actualClauseSignedWord 0 ((p,r₂),sgn) ↔
      clauseLocalWarnings r₁=clauseLocalWarnings r₂ := by
  let w : SignedClauseWorld×ℕ := (((p,r₁),sgn),0)
  let z : SignedClauseWorld×ℕ := (((p,r₂),sgn),0)
  have hv : w.2<3 := by change 0 < 3; decide
  have hz : z.2<3 := by change 0 < 3; decide
  constructor
  · intro h
    have hi (i : Fin 3) : fullWordAt 0 (nativeClauseWordStream w) i.val =
        fullWordAt 0 (nativeClauseWordStream z) i.val := by
      unfold fullWordAt
      rw [clauseWordStream_fst 0 w hv,clauseWordStream_fst 0 z hz]
      exact congrArg (fun a : CountedReport (SignedLiteralEdgeReport 0)=>
        if h : i.val<a.1 then a.2 ⟨i.val,h⟩ else defaultSignedEdge 0) h
    have hb (i : Fin 3) : (literalFront i (clauseLocalWarnings r₁)).1 =
        (literalFront i (clauseLocalWarnings r₂)).1 :=
      (clauseWordStream_own_bit w hv i).symm.trans
        ((congrArg (fun a : SignedLiteralEdgeReport 0=>a.2.2.1) (hi i)).trans
          (clauseWordStream_own_bit z hz i))
    exact Prod.ext (hb 0) (Prod.ext (hb 1) (hb 2))
  · intro h
    have hP : genuineClauseRootPublic w=genuineClauseRootPublic z :=
      Prod.ext rfl (Prod.ext (Prod.ext h rfl) rfl)
    have e := congrArg (clauseWordFromPublic 0) hP
    rw [clauseWordFromPublic_actual,clauseWordFromPublic_actual] at e
    exact e

theorem actualClauseDepthZeroWord_conditioned_children :
    ∀ᵐ p ∂clauseBareLaw,∀ᵐ r ∂clauseLegalMeasure p,∀ sgn : Fin 3→Bool,
      let b := clauseLocalWarnings r
      ProbabilityTheory.cond (clauseLegalMeasure p)
        ((fun u=>actualClauseSignedWord 0 ((p,u),sgn)) ⁻¹' {actualClauseSignedWord 0 ((p,r),sgn)}) =
      (ProbabilityTheory.cond (halfFullKernel p.1) (variableBitEvent b.1)).prod
        ((ProbabilityTheory.cond (halfFullKernel p.2.1) (variableBitEvent b.2.1)).prod
          (ProbabilityTheory.cond (halfFullKernel p.2.2) (variableBitEvent b.2.2))) := by
  filter_upwards [rawClauseKernel_normalizer] with p hp
  have h0 : rawClauseKernel p allFalseMarksᶜ ≠ 0 := by
    rw [hp.1]
    exact (ENNReal.ofReal_pos.mpr hp.2).ne'
  have hL : clauseLegalMeasure p = ProbabilityTheory.cond (rawClauseKernel p) allFalseMarksᶜ := by
    ext S hS
    rw [clauseLegalMeasure,keepKernel_apply_of_ne_zero _ _ _ _ h0 S hS,
      ProbabilityTheory.cond_apply allFalseMarks_measurable.compl _]
    rw [Set.inter_comm,div_eq_mul_inv,mul_comm]
  have hk : ∀ᵐ r ∂clauseLegalMeasure p,r∈allFalseMarksᶜ := by
    rw [hL]
    exact ae_cond_mem allFalseMarks_measurable.compl
  filter_upwards [hk] with r hr
  intro sgn b
  let A := variableBitEvent b.1
  let B := variableBitEvent b.2.1
  let C := variableBitEvent b.2.2
  have hA : MeasurableSet A := variableBitEvent_measurable _
  have hB : MeasurableSet B := variableBitEvent_measurable _
  have hC : MeasurableSet C := variableBitEvent_measurable _
  have hF : (fun u=>actualClauseSignedWord 0 ((p,u),sgn)) ⁻¹'
      {actualClauseSignedWord 0 ((p,r),sgn)}=A ×ˢ (B ×ˢ C) := by
    ext u
    change actualClauseSignedWord 0 ((p,u),sgn)=actualClauseSignedWord 0 ((p,r),sgn) ↔ _
    rw [actualClauseDepthZero_eq_iff_localWarnings]
    exact ⟨fun e=> ⟨congrArg Prod.fst e,congrArg (Prod.fst ∘ Prod.snd) e,
        congrArg (Prod.snd ∘ Prod.snd) e⟩,
      fun e=>Prod.ext e.1 (Prod.ext e.2.1 e.2.2)⟩
  have hSub : A ×ˢ (B ×ˢ C) ⊆ allFalseMarksᶜ := by
    intro u hu
    change u∈A ×ˢ (B ×ˢ C) at hu
    intro ha
    have e : clauseLocalWarnings u = b := Prod.ext hu.1 (Prod.ext hu.2.1 hu.2.2)
    exact hr ⟨(congrArg Prod.fst e).symm.trans ha.1,
      (congrArg (Prod.fst ∘ Prod.snd) e).symm.trans ha.2.1,
      (congrArg (Prod.snd ∘ Prod.snd) e).symm.trans ha.2.2⟩
  rw [hF,hL,cond_cond_eq_cond_inter allFalseMarks_measurable.compl (hA.prod (hB.prod hC)),
    inter_eq_right.mpr hSub]
  unfold rawClauseKernel
  rw [Kernel.parallelComp_apply,Kernel.parallelComp_apply,← cond_product_rect _ _ hA (hB.prod hC),
    ← cond_product_rect _ _ hB hC]

#print axioms actualClauseDepthZero_eq_iff_localWarnings
#print axioms actualClauseDepthZeroWord_conditioned_children
end Response.SATModel.EnergyBridge
