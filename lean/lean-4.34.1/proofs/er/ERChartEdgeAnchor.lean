module

public import ERChartEdgeRead
public import Response.ERLower.QRSColourAnchor
@[expose] public section

/-! Evaluate the edge price at both disclosure endpoints. -/
noncomputable section
namespace Response.ERLower.Chart
open MeasureTheory Finset Filter Response.ER QRSColour Response.ER.Probe
open scoped Classical Topology

variable {k n : ℕ} {d : ℝ} (hk : 2 ≤ k)

variable {P : ER.Law} {μ : ProbabilityMeasure (T k)}

theorem kernel_read (z : T k × T k) :
    compactColourKernel hk (col k) (u k) z =
      entropyMass (livePair z.1.2.val z.2.2.val / q k z.1.1 z.2.1) := by
  have hn : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  change entropyMass ((1 - compactDot (col k).P z) /
    (1 - geometricArg k (scaledPrior (1/k) (u k)) z)) = _
  simp only [compactDot,geometricArg,pairTensor,FunLike.coe_sum,Finset.sum_apply,
    _root_.smul_apply,_root_.mul_apply,ContinuousMap.comp_apply,
    ContinuousMap.fst_apply,ContinuousMap.snd_apply,smul_eq_mul,scaled]
  refine congrArg (fun a => entropyMass (livePair z.1.2.val z.2.2.val / a)) ?_
  unfold q
  field_simp

theorem flat_edge
    (a : ∀ᵐ t ∂μ.toMeasure, ∀ i, t.2.val i = (1-t.1.val)/(k:ℝ)) :
    compactEdgeMixed (compactColourKernel hk (col k) (u k)) μ μ = 0 := by
  unfold compactEdgeMixed
  apply integral_eq_zero_of_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae a,Measure.quasiMeasurePreserving_snd.ae a]
    with z hz ht
  have hx : z.1.2.val = symVec k z.1.1 := funext hz
  have hy : z.2.2.val = symVec k z.2.1 := funext ht
  rw [kernel_read,hx,hy,pair_q hk,div_self (q_pos hk _ _).ne']
  simp [entropyMass]

theorem pure_pair (a b : Option (Fin k)) :
    livePair (revealedLetter a).p (revealedLetter b).p = 0 ∨
    livePair (revealedLetter a).p (revealedLetter b).p = 1 := by
  cases a with
  | none => simp [livePair,revealedLetter]
  | some i =>
    simp only [livePair,revealedLetter,Option.some.injEq,ite_mul,one_mul,zero_mul,sum_ite_eq,
      mem_univ,ite_true]
    split <;> simp

theorem pure_edge (h : Balanced P μ)
    (a : ∀ᵐ t ∂μ.toMeasure, ∃ b, (col k).letter t = revealedLetter b) :
    compactEdgeMixed (compactColourKernel hk (col k) (u k)) μ μ =
      -(∫ z, Real.log (q k z.1 z.2) ∂P.toMeasure.prod P.toMeasure) := by
  let g (s t : UnitInterval) := -Real.log (q k s t) / q k s t
  have cq : Continuous (fun z : UnitInterval × UnitInterval => q k z.1 z.2) := by
    unfold q; fun_prop
  have cg : Continuous (Function.uncurry g) :=
    (cq.log (fun z => (q_pos hk z.1 z.2).ne')).neg.div cq (fun z => (q_pos hk z.1 z.2).ne')
  refine Eq.trans ?_ ((h.pair hk g cg).trans ?_)
  · apply integral_congr_ae
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae a,Measure.quasiMeasurePreserving_snd.ae a]
      with z hz ht
    obtain ⟨b,hb⟩ := hz
    obtain ⟨c,hc⟩ := ht
    have hx : z.1.2.val = (revealedLetter b).p := congrArg Channel.Letter.p hb
    have hy : z.2.2.val = (revealedLetter c).p := congrArg Channel.Letter.p hc
    rw [kernel_read,hx,hy,entropy_indicator _ (q_pos hk _ _) (pure_pair b c),mul_comm]
  rw [← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun z => div_mul_cancel₀ _ (q_pos hk z.1 z.2).ne')

#print axioms flat_edge
#print axioms pure_edge
end Response.ERLower.Chart
