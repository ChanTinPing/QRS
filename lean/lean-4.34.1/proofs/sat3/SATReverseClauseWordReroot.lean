module

public import SATReverseClauseCavityWord
public import SATEnergyActualWordConditional
@[expose] public section

/-! Re-root every literal clause occurrence at its original port
without collapsing repeated symbols. The independent mark factor
is the chosen occurrence and the three original signs, not a fake
new sign draw for each next word. -/
noncomputable section
open scoped Classical ENNReal BigOperators
open Set Filter MeasureTheory ProbabilityTheory
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

abbrev ClauseMarkWorld := Fin 3×(Fin 3→Bool)

def clauseSignLaw : Measure (Fin 3→Bool) := Measure.pi (fun _=>probeMeasure fairBitLaw)

def clausePortMarkIntensity : Measure ClauseMarkWorld :=
  (Measure.count : Measure (Fin 3)).prod clauseSignLaw

def rerootedClauseWord (d : ℕ) (w : LiteralEdgeWorld×ClauseMarkWorld) :
    AtWordPort (SignedLiteralEdgeReport d) :=
  clauseWordFromCavityAt d w.2.1 (clauseNativeSnapshots d w.1).1
    ((bipartiteSplit w.1).2,w.2.2)

theorem rerootedClauseWord_measurable (d : ℕ) : Measurable (rerootedClauseWord d) := by
  let g (i : Fin 3) (p : LiteralEdgeWorld×(Fin 3→Bool)) : AtWordPort (SignedLiteralEdgeReport d) :=
    rerootedClauseWord d (p.1,i,p.2)
  have h (i : Fin 3) : Measurable (g i) := by
    let A := fun p : LiteralEdgeWorld×(Fin 3→Bool) =>
        ((clauseNativeSnapshots d p.1).1,((bipartiteSplit p.1).2,p.2))
    let B := fun p : ClauseHalfSnapshot d×(ClauseRecord×(Fin 3→Bool)) =>
      clauseWordFromCavityAt d i p.1 p.2
    have hA : Measurable A :=
      (((clauseHalfSnapshot_measurable d).comp
        ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).comp
        measurable_fst).prodMk ((measurable_snd.comp
          (bipartiteSplit_measurable.comp measurable_fst)).prodMk measurable_snd)
    have hB : Measurable B :=
      measurable_from_prod_countable_right (fun a => clauseWordFromCavityAt_measurable d i a)
    exact hB.comp hA
  let f (p : Fin 3×(LiteralEdgeWorld×(Fin 3→Bool))) := g p.1 p.2
  have hf : Measurable f := measurable_from_prod_countable_right h
  exact hf.comp ((measurable_fst.comp measurable_snd).prodMk
    (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

theorem rerootedClauseWord_actual (d : ℕ) (w : SignedClauseWorld) (i : Fin 3) :
    rerootedClauseWord d (literalClauseFront i w.1,i,w.2)=actualClauseNamedRead d (w,i.val) :=
  clauseWordFromCavityAt_actual d i w

theorem named_constant_three_lintegral {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) {f : Ω×ℕ→ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p,f p ∂namedPhysicalPorts μ (fun _=>3)) =
      ∑ i : Fin 3, ∫⁻ w,f (w,i.val) ∂μ := by
  rw [namedPhysicalPorts,lintegral_sum_measure]
  have h (j : ℕ) : (∫⁻ p,f p ∂Measure.map (fun x : Ω=>(x,j)) (μ.restrict {x | j<3})) =
      if j<3 then ∫⁻ w,f (w,j) ∂μ else 0 := by
    by_cases hj : j<3
    · rw [ite_eq_left hj,show {x : Ω | j<3}=univ by ext x; simp [hj],Measure.restrict_univ]
      exact lintegral_map hf (measurable_id.prodMk measurable_const)
    · simp [hj]
  simp_rw [h]
  rw [tsum_eq_sum (s:=Finset.range 3) (fun j hj=>ite_eq_right (fun h=>hj (Finset.mem_range.mpr h))),
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl (fun i _=>ite_eq_left i.isLt)

theorem actualClauseAtPort_rerooted (d : ℕ) :
    atWordPortLaw (actualClauseSignedWordLaw d) =
      ENNReal.ofReal Boundary.density •
        ((rootedClauseWarningLaw.prod clausePortMarkIntensity).map (rerootedClauseWord d)) := by
  refine Measure.ext fun s hs=>?_
  let g : AtWordPort (SignedLiteralEdgeReport d)→ℝ≥0∞ := s.indicator 1
  have hg : Measurable g := measurable_const.indicator hs
  rw [← actualClauseNamedRead_word d]
  rw [← lintegral_indicator_one hs,lintegral_map hg (actualClauseNamedRead_measurable d),
    _root_.smul_apply,smul_eq_mul,← lintegral_indicator_one hs,lintegral_map hg
      (rerootedClauseWord_measurable d),actualClauseNamedWorldLaw]
  have hR : Measurable (fun p : SignedClauseWorld×ℕ=>g (actualClauseNamedRead d p)) :=
    hg.comp (actualClauseNamedRead_measurable d)
  rw [named_constant_three_lintegral _ hR]
  have h (i : Fin 3) : (∫⁻ w,g (actualClauseNamedRead d (w,i.val))
      ∂ENNReal.ofReal Boundary.density • actualClauseSignedWordBase) =
      ENNReal.ofReal Boundary.density *
        (∫⁻ w : SignedClauseWorld,g (rerootedClauseWord d (w.1,i,w.2)) ∂actualClauseSignedWordBase) := by
    rw [lintegral_smul_measure,smul_eq_mul]
    simp_rw [← rerootedClauseWord_actual d _ i]
    have hM : MeasurePreserving (fun w : SignedClauseWorld => (literalClauseFront i w.1,w.2))
        actualClauseSignedWordBase actualClauseSignedWordBase :=
      measurePreserving_pair (literalFront_rooted_preserving i) (MeasurePreserving.id _)
    have hF : Measurable (fun w : SignedClauseWorld=>g (rerootedClauseWord d (w.1,i,w.2))) :=
      hg.comp ((rerootedClauseWord_measurable d).comp
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
    rw [hM.lintegral_comp hF]
  simp_rw [h,← Finset.mul_sum]
  apply congrArg (fun x : ℝ≥0∞=>ENNReal.ofReal Boundary.density*x)
  let H := fun (w : LiteralEdgeWorld×ClauseMarkWorld)=>g (rerootedClauseWord d w)
  have hM : Measurable H := hg.comp (rerootedClauseWord_measurable d)
  change (∑ i : Fin 3,∫⁻ w,H (w.1,i,w.2) ∂actualClauseSignedWordBase) =
    ∫⁻ w,H w ∂rootedClauseWarningLaw.prod clausePortMarkIntensity
  rw [lintegral_prod _ hM.aemeasurable]
  have hp (w : LiteralEdgeWorld) : (∫⁻ z,H (w,z) ∂clausePortMarkIntensity)=
      ∑ i : Fin 3,∫⁻ signs,H (w,i,signs) ∂clauseSignLaw := by
    have hW : Measurable (fun z : ClauseMarkWorld=>H (w,z)) := hM.comp measurable_prodMk_left
    rw [clausePortMarkIntensity,lintegral_prod _ hW.aemeasurable,lintegral_count,tsum_fintype]
  simp_rw [hp]
  have hN (i : Fin 3) : Measurable (fun w : LiteralEdgeWorld =>
      ∫⁻ signs,H (w,i,signs) ∂clauseSignLaw) :=
    (hM.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).lintegral_prod_right'
  rw [lintegral_finsetSum _ (fun i _=>hN i)]
  apply Finset.sum_congr rfl
  intro i _
  have hm : Measurable (fun w : SignedClauseWorld=>H (w.1,i,w.2)) :=
    hM.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  exact lintegral_prod _ hm.aemeasurable

#print axioms rerootedClauseWord_actual
#print axioms actualClauseAtPort_rerooted
end Response.SATModel.ReverseReport

