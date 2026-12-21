module

public import SATEnergyPhysicalPortMoveLast
public import SATEnergyActualVariableWords
public import SATEnergyActualSlotLayerAE
public import SATEnergyPoissonCampbellNonnegative
@[expose] public section

/-! Average the true positive variable sockets by Campbell **after** the
named-occurrence reindexing identity, so the old selected configuration
remains the same. The resulting intensity is one rate particle times
the actual signed edge report with sign fixed to true. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open MeasureTheory ProbabilityTheory Filter
namespace Response.SATModel.EnergyBridge

def actualPortProbe (d : ℕ) (f : SignedLiteralEdgeReport d→ℝ≥0∞) (s : Bool) (j : ℕ)
    (p : WholeStar) : ℝ≥0∞ :=
  ∫⁻ r,f (variablePortSymbol d s j (p,r)) ∂halfFullKernel (gatherStar p)

theorem actualPortProbe_measurable (d : ℕ) {f : SignedLiteralEdgeReport d→ℝ≥0∞}
    (hf : Measurable f) (s : Bool) (j : ℕ) : Measurable (actualPortProbe d f s j) := by
  let G := fun w : RootVariableWorld=>f (variablePortSymbol d s j w)
  have hG : Measurable G := hf.comp (variablePortSymbol_measurable d s j)
  have h := hG.lintegral_kernel_prod_right' (κ:=rootedVariableMarkedKernel)
  unfold actualPortProbe
  have hh : Measurable (fun p : WholeStar =>
      ∫⁻ r,f (variablePortSymbol d s j (p,r)) ∂halfFullKernel (gatherStar p)) := by
    simpa only [rootedVariableMarkedKernel,Kernel.comap_apply,G] using h
  exact hh

def positivePortSum (d : ℕ) (f : SignedLiteralEdgeReport d→ℝ≥0∞) (p : WholeStar) : ℝ≥0∞ :=
  ∑ j : Fin p.1.1,actualPortProbe d f true j.val p

theorem positivePortSum_measurable (d : ℕ) {f : SignedLiteralEdgeReport d→ℝ≥0∞}
    (hf : Measurable f) : Measurable (positivePortSum d f) := by
  let F : WholeStar×ℕ→ℝ≥0∞ := fun p=>∑ j : Fin p.2,actualPortProbe d f true j.val p.1
  have hF : Measurable F := by
    apply measurable_from_prod_countable_left
    intro n
    change Measurable (fun p : WholeStar=>∑ i : Fin n,actualPortProbe d f true i.val p)
    exact Finset.measurable_sum Finset.univ (fun (i : Fin n) _ => actualPortProbe_measurable d hf true i.val)
  exact hF.comp (measurable_id.prodMk (countedDegreeNat_measurable.comp measurable_fst))

def oppositeMarkedProbe (d : ℕ) (f : SignedLiteralEdgeReport d→ℝ≥0∞)
    (w : (WholeClauseHalf×CountedReport WholeClauseHalf)×CountedReport WholeClauseHalf) : ℝ≥0∞ :=
  appendedEdgeProbe d f ((w.1.2,w.2),w.1.1)

theorem oppositeMarkedProbe_measurable (d : ℕ) {f : SignedLiteralEdgeReport d→ℝ≥0∞}
    (hf : Measurable f) : Measurable (oppositeMarkedProbe d f) :=
  (appendedEdgeProbe_measurable d hf).comp
    (((measurable_snd.comp measurable_fst).prodMk measurable_snd).prodMk
      (measurable_fst.comp measurable_fst))

def markedPositivePortSum (d : ℕ) (f : SignedLiteralEdgeReport d→ℝ≥0∞)
    (p : WholeStar) : ℝ≥0∞ :=
  countedMark (fun x=>oppositeMarkedProbe d f (x,p.2)) p.1

set_option maxHeartbeats 1000000 in
theorem markedPositivePortSum_measurable (d : ℕ) {f : SignedLiteralEdgeReport d→ℝ≥0∞}
    (hf : Measurable f) : Measurable (markedPositivePortSum d f) := by
  let F : WholeStar×ℕ→ℝ≥0∞ := fun p=>∑ j : Fin p.2,
    oppositeMarkedProbe d f ((rawClauseAt j.val p.1.1,removeClausePort j.val p.1.1),p.1.2)
  have hF : Measurable F := by
    apply measurable_from_prod_countable_left
    intro n
    change Measurable (fun p : WholeStar=>∑ j : Fin n,
      oppositeMarkedProbe d f ((rawClauseAt j.val p.1,removeClausePort j.val p.1),p.2))
    exact Finset.measurable_sum Finset.univ (fun (j : Fin n) _ =>
      (oppositeMarkedProbe_measurable d hf).comp
        ((((rawClauseAt_measurable j.val).prodMk (removeClausePort_measurable j.val)).comp measurable_fst).prodMk measurable_snd))
  have h := hF.comp (measurable_id.prodMk (countedDegreeNat_measurable.comp (measurable_fst :
    Measurable (Prod.fst : WholeStar→CountedReport WholeClauseHalf))))
  have he : markedPositivePortSum d f=F∘(fun p=> (p,p.1.1)) := by
    funext p
    rcases p with ⟨⟨_ | n,a⟩,b⟩
    · simp [F,markedPositivePortSum,countedMark]
    · change (∑ j : Fin (n+1),oppositeMarkedProbe d f ((a j,⟨n,Fin.removeNth j a⟩),b))=_
      apply Finset.sum_congr rfl
      intro j _
      have hj : j.val<n+1 := j.isLt
      simp [rawClauseAt,pickCounted,removeClausePort,hj]
  rw [he]
  exact h

theorem actualStar_integral_positive_layers {F : WholeStar→ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ p,F p ∂wholeStarLaw) =
      ∑' k, ENNReal.ofReal (Response.ER.poissonMass (max Response.SATModel.Boundary.rate 0) k) *
        (∫⁻ u : (Fin k→WholeClauseHalf)×CountedReport WholeClauseHalf,F (⟨k,u.1⟩,u.2)
          ∂(piReport wholeChildPrior.toMeasure k).prod wholeStarArm.toMeasure) := by
  let W := fun k => ENNReal.ofReal (Response.ER.poissonMass (max Response.SATModel.Boundary.rate 0) k)
  change (∫⁻ p,F p ∂(Measure.sum (fun k=>W k • (arityLayer wholeChildPrior k).toMeasure)).prod wholeStarArm.toMeasure)=_
  rw [Measure.prod_sum_left,lintegral_sum_measure]
  congr 1
  funext k
  rw [Measure.prod_smul_left,lintegral_smul_measure]
  congr 1
  let H : (Fin k→WholeClauseHalf)×CountedReport WholeClauseHalf→WholeStar :=
    Prod.map (Sigma.mk (β:=fun n : ℕ=>Fin n→WholeClauseHalf) k) id
  have hm : Measurable H := (measurable_sigma_mk_of k).prodMap measurable_id
  change _ = ∫⁻ u,F (H u) ∂(piReport wholeChildPrior.toMeasure k).prod wholeStarArm.toMeasure
  rw [← lintegral_map hF hm]
  congr 1
  unfold H
  rw [← Measure.map_prod_map _ _ (measurable_sigma_mk_of k) measurable_id,Measure.map_id]
  rfl

theorem actualPositiveMarkSum_integrals (d : ℕ) {f : SignedLiteralEdgeReport d→ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p,positivePortSum d f p ∂wholeStarLaw) =
      ∫⁻ p,markedPositivePortSum d f p ∂wholeStarLaw := by
  rw [actualStar_integral_positive_layers (positivePortSum_measurable d hf),
    actualStar_integral_positive_layers (markedPositivePortSum_measurable d hf)]
  congr 1
  funext n
  congr 1
  cases n with
  | zero => simp [positivePortSum,markedPositivePortSum,countedMark]
  | succ n =>
      have ho (j : Fin (n+1)) :
          ∀ᵐ u ∂(piReport wholeChildPrior.toMeasure (n+1)).prod wholeStarArm.toMeasure,
            actualPortProbe d f true j.val (⟨n+1,u.1⟩,u.2) =
              appendedEdgeProbe d f ((⟨n,Fin.removeNth j u.1⟩,u.2),u.1 j) := by
        filter_upwards [fixedPhysicalLayer_ae' actualHalf_cond_selected (n+1),
          fixedPhysicalReorderedLayer_ae actualHalf_cond_selected (moveLastIndex j)] with u h₁ h₂
        exact actualHalf_portRead_moveLast d n hf u.1 u.2 j h₁ h₂
      apply lintegral_congr_ae
      filter_upwards [ae_all_iff.2 ho] with u hu
      exact Finset.sum_congr rfl (fun j _=>hu j)

theorem actualPositiveWordPalm (d : ℕ) {f : SignedLiteralEdgeReport d→ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p,positivePortSum d f p ∂wholeStarLaw) =
      ENNReal.ofReal Response.SATModel.Boundary.rate *
        ∫⁻ z,f (signedActualEdgeReport d (z,true)) ∂rootedClauseWarningLaw := by
  rw [actualPositiveMarkSum_integrals d hf,← actualLastPort_matches_edge d hf]
  let ν := wholeChildPrior.toMeasure
  let ρ := wholeStarArm.toMeasure
  let e := ENNReal.ofReal Response.SATModel.Boundary.rate
  let G := markedPositivePortSum d f
  have hG : Measurable G := markedPositivePortSum_measurable d hf
  have hswap : MeasurePreserving (Prod.swap : WholeStar→WholeStar) wholeStarLaw wholeStarLaw :=
    Measure.measurePreserving_swap
  rw [← hswap.lintegral_comp hG]
  change (∫⁻ p,G p.swap ∂ρ.prod ρ) =
    e*(∫⁻ w,appendedEdgeProbe d f w ∂(ρ.prod ρ).prod ν)
  rw [lintegral_prod (fun p : WholeStar=>G p.swap) (hG.comp measurable_swap).aemeasurable]
  change (∫⁻ b,∫⁻ a,countedMark (fun x=>oppositeMarkedProbe d f (x,b)) a ∂ρ ∂ρ)=_
  have hC (b : CountedReport WholeClauseHalf) :
      (∫⁻ a,countedMark (fun x=>oppositeMarkedProbe d f (x,b)) a ∂ρ) =
        e * (∫⁻ x,oppositeMarkedProbe d f (x,b) ∂ν.prod ρ) := by
    exact countedPoisson_mark_lintegral wholeChildPrior Response.SATModel.Boundary.rate_pos.le _
      ((oppositeMarkedProbe_measurable d hf).comp measurable_prodMk_right)
  simp_rw [hC]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply congrArg (fun x : ℝ≥0∞=>e*x)
  let F : (CountedReport WholeClauseHalf)×(WholeClauseHalf×CountedReport WholeClauseHalf)→ℝ≥0∞ :=
    fun z=>oppositeMarkedProbe d f (z.2,z.1)
  have hF : Measurable F := (oppositeMarkedProbe_measurable d hf).comp measurable_swap
  rw [← lintegral_prod F hF.aemeasurable]
  have hMP := (Measure.measurePreserving_swap (μ:=ν) (ν:=ρ.prod ρ)).comp
    ((measurePreserving_prodAssoc ν ρ ρ).comp (Measure.measurePreserving_swap (μ:=ρ) (ν:=ν.prod ρ)))
  have hFix : F=appendedEdgeProbe d f ∘ (fun z : (CountedReport WholeClauseHalf)×(WholeClauseHalf×CountedReport WholeClauseHalf) =>
    ((z.2.2,z.1),z.2.1)) := rfl
  rw [hFix]
  exact hMP.lintegral_comp (appendedEdgeProbe_measurable d hf)

#print axioms actualPositiveMarkSum_integrals
#print axioms actualPositiveWordPalm
end Response.SATModel.EnergyBridge
