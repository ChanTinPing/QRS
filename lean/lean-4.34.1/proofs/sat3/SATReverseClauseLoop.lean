module

public import SATReverseClausePairCost
@[expose] public section

/-! One marked clause and two incoming variable warnings, keeping
the same actual pair and all of its original public data. -/
noncomputable section
open scoped Classical ENNReal Topology ProbabilityTheory
open MeasureTheory ProbabilityTheory InformationTheory Response.SATModel.EnergyBridge Filter Set
namespace Response.SATModel.ReverseReport

variable {d : ℕ} {Γ : SignedReports d}

theorem clausePay_measurable (K : HalfReader d) : Measurable (clausePay K) := by
  let f := fun x : ClauseHalfSnapshot d × ClauseHalfSnapshot d =>
    hitPayment K x.1 x.2 + hitPayment K x.2 x.1
  exact (measurable_of_countable f).comp (((clauseHalfSnapshot_measurable d).comp
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
    ((clauseHalfSnapshot_measurable d).comp
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))))

def clauseEnvelope (K : HalfReader d) (y : ClauseLabel d) :=
  ∫⁻ c,clausePay K c ∂clauseFixedCavity d y

theorem FullReader.paired_clause_bound (E : FullReader Γ) (K : HalfReader d)
    (a b : SignedLiteralEdgeReport d) (hs : a.1=b.1)
    (ha : a.2.2.1=false) (hb : b.2.2.1=true)
    {y : ClauseLabel d} (h₀ : edgeLastClause d a.2=y) (h₁ : edgeLastClause d b.2=y)
    (hy : y.2=false) (hp : clauseCavityRecordLaw (clauseLabelCell d y)≠0) :
    localTV (E.regenerate (canonical K) true a) (E.regenerate (canonical K) true b) ≤
      clauseEnvelope K y := by
  let M := clauseFixedCavity d y
  let N := ProbabilityTheory.cond clausePortMarkIntensity (knownClauseEntrySign b.1)
  let _ : IsProbabilityMeasure M := cond_isProbabilityMeasure hp
  let _ : IsFiniteMeasure clausePortMarkIntensity := by
    unfold clausePortMarkIntensity clauseSignLaw
    infer_instance
  let _ : IsProbabilityMeasure N := cond_isProbabilityMeasure (clause_word_positive_mark_support b.1)
  let f := clauseContinuationRead d (knownClauseParent d a.2)
  let g := clauseContinuationRead d (knownClauseParent d b.2)
  have he : ∀ᵐ c ∂M,c ∈ clauseLabelCell d y :=
    ae_cond_mem (((measurableSet_singleton y).preimage (literalClauseLabel_measurable d)))
  have hu : ∀ᵐ z ∂M.prod N,
      ENNReal.ofReal (jointEventTV (E.childRead (canonical K) true (f z))
        (E.childRead (canonical K) true (g z))) ≤ clausePay K z.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with z hz
    have hu : literalClauseLabel d z.1=y := hz
    exact E.clause_tv K _ _ ha hb z ((congrArg Prod.snd hu).trans hy)
  have hv := tv_common_push (M.prod N) f g (clauseContinuationRead_measurable _ _)
    (clauseContinuationRead_measurable _ _) (E.childRead (canonical K) true) _ hu
  have hkm : Measurable (fun z : ClauseRecord×ClauseMarkWorld=>clausePay K z.1) := (clausePay_measurable K).comp measurable_fst
  rw [lintegral_prod _ hkm.aemeasurable] at hv
  simp only [lintegral_const,measure_univ,mul_one] at hv
  unfold localTV regenerate effectiveDraw
  simp only [↓reduceIte,h₀,h₁,hp,hs]
  exact hv

def loopError (E : FullReader Γ) (K : HalfReader d) (s : Bool) (a : SignedLiteralEdgeReport d) :=
  localTV (canonical K s a) (E.regenerate (canonical K) s a)

theorem loop_triangle (P Q R S : ProbabilityMeasure (Output d)) :
    localTV P Q ≤ localTV P R + localTV Q S + localTV R S := by
  refine (localTV_triangle P R Q).trans ?_
  have he := (localTV_triangle R S Q).trans (add_le_add le_rfl (localTV_rev S Q))
  rw [add_right_comm,add_assoc]
  exact add_le_add le_rfl he

theorem FullReader.clause_loop (E : FullReader Γ) (K : HalfReader d)
    (a b : SignedLiteralEdgeReport d) {u : Bool} (hs : a.1=u) (ht : b.1=u)
    (ha : a.2.2.1=false) (hb : b.2.2.1=true)
    {y : ShapesAt d} (h₀ : edgeLastClause d a.2=(y,false)) (h₁ : edgeLastClause d b.2=(y,false))
    (hp : clauseCavityRecordLaw (clauseLabelCell d (y,false))≠0) :
    ENNReal.ofReal (gapSign (fun v=>forwardCla K v (y,false)) u) ≤
      loopError E K true a + loopError E K true b + clauseEnvelope K (y,false) := by
  have h := (loop_triangle (canonical K true a) (canonical K true b)
    (E.regenerate (canonical K) true a) (E.regenerate (canonical K) true b)).trans
      (add_le_add le_rfl (E.paired_clause_bound K a b (hs.trans ht.symm) ha hb h₀ h₁ rfl hp))
  have he : ENNReal.ofReal (gapSign (fun v=>forwardCla K v (y,false)) u) =
      localTV (canonical K true a) (canonical K true b) := by
    simp only [canonical,↓reduceIte,h₀,h₁,ha,hb,hs,ht]
    rfl
  rw [he]
  exact h

#print axioms FullReader.clause_loop
end Response.SATModel.ReverseReport
