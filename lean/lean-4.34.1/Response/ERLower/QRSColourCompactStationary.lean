module

public import Response.ERLower.QRSColourCompactPush
public import Mathlib.Analysis.Calculus.Deriv.Pow
@[expose] public section

open scoped Classical BigOperators Topology ENNReal
open MeasureTheory Real Finset Filter Response.ER
noncomputable section
namespace Response.ERLower.QRSColour

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] [MeasurableSpace T]
  [BorelSpace T] [SecondCountableTopology T] [TopologicalSpace.PseudoMetrizableSpace T] {k : ℕ}

def mixPhysical (μ ν : ProbabilityMeasure T) (t : ℝ) :=
  selectorLaw (selectorSegment t) (twoLaws μ ν)

omit [TopologicalSpace T] [CompactSpace T] [T2Space T] [BorelSpace T]
  [SecondCountableTopology T] [TopologicalSpace.PseudoMetrizableSpace T] in
theorem compact_mix_measure (μ ν : ProbabilityMeasure T) {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    (mixPhysical μ ν t).toMeasure =
      ENNReal.ofReal (1-t) • μ.toMeasure+ENNReal.ofReal t • ν.toMeasure := by
  unfold mixPhysical
  rw [selector_measure,Fintype.sum_bool]
  simp [selector_segment_read ht,selectorOrigin,selectorVelocity,twoLaws,sub_eq_add_neg,add_comm]

theorem compact_edge_path_polynomial (K : C(T×T,ℝ)) (μ ν : ProbabilityMeasure T)
    {t : ℝ} (ht : t∈Set.Icc (0:ℝ) 1) :
    compactEdgeMixed K (mixPhysical μ ν t) (mixPhysical μ ν t) =
      ((1-t)^2*compactEdgeMixed K μ μ) +
        (1-t)*t*(compactEdgeMixed K μ ν+compactEdgeMixed K ν μ)+t^2*compactEdgeMixed K ν ν := by
  let a := ENNReal.ofReal (1-t)
  let b := ENNReal.ofReal t
  have hi (i j : ℝ≥0∞) (hi : i≠⊤) (hj : j≠⊤) (α β : ProbabilityMeasure T) :
      Integrable K ((i*j) • (α.toMeasure.prod β.toMeasure)) :=
    (K.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).smul_measure
      (ENNReal.mul_ne_top hi hj)
  unfold compactEdgeMixed
  rw [compact_mix_measure μ ν ht]
  change (∫ z,K z ∂(a • μ.toMeasure+b • ν.toMeasure).prod (a • μ.toMeasure+b • ν.toMeasure))=_
  rw [Measure.add_prod,Measure.prod_add,Measure.prod_add]
  simp only [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul]
  have ha : a≠⊤ := ENNReal.ofReal_ne_top
  have hb : b≠⊤ := ENNReal.ofReal_ne_top
  rw [integral_add_measure ((hi a a ha ha μ μ).add_measure (hi b a hb ha μ ν))
      ((hi a b ha hb ν μ).add_measure (hi b b hb hb ν ν)),
    integral_add_measure (hi a a ha ha μ μ) (hi b a hb ha μ ν),
    integral_add_measure (hi a b ha hb ν μ) (hi b b hb hb ν ν)]
  simp only [integral_smul_measure,ENNReal.toReal_mul,a,b,ENNReal.toReal_ofReal
    (sub_nonneg.mpr ht.2),ENNReal.toReal_ofReal ht.1,smul_eq_mul]
  ring

theorem compact_edge_path_derivative (K : C(T×T,ℝ)) (μ ν : ProbabilityMeasure T) :
    HasDerivWithinAt (fun t => compactEdgeMixed K (mixPhysical μ ν t) (mixPhysical μ ν t))
      (compactEdgeMixed K μ ν+compactEdgeMixed K ν μ-2*compactEdgeMixed K μ μ) (Set.Icc 0 1) 0 := by
  let A := compactEdgeMixed K μ μ
  let B := compactEdgeMixed K μ ν+compactEdgeMixed K ν μ
  let C := compactEdgeMixed K ν ν
  have h1 : HasDerivAt (fun t : ℝ => A+t*(B-2*A)) (B-2*A) 0 := by
    simpa only [id_eq,one_mul] using (((hasDerivAt_id (0:ℝ)).mul_const (B-2*A)).const_add A)
  have h2 : HasDerivAt (fun t : ℝ => t^2*(A-B+C)) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0:ℝ)).mul_const (A-B+C)
  have h := (h1.add h2).hasDerivWithinAt (s:=Set.Icc 0 1)
  simp only [add_zero] at h
  apply h.congr
  · intro t ht
    rw [compact_edge_path_polynomial K μ ν ht]
    simp only [Pi.add_apply]
    unfold A B C
    ring
  · rw [compact_edge_path_polynomial K μ ν (by norm_num)]
    simp [A,Pi.add_apply]

omit [CompactSpace T] [T2Space T] [MeasurableSpace T] [BorelSpace T]
  [SecondCountableTopology T] [TopologicalSpace.PseudoMetrizableSpace T] in
theorem compact_colour_kernel_swap (hk : 2≤k) (P : ColourFamily T k) (u : C(T,UnitInterval))
    (x y : T) : compactColourKernel hk P u (x,y)=compactColourKernel hk P u (y,x) := by
  have hz : compactDot P.P (x,y)=compactDot P.P (y,x) := by
    simp only [compactDot,FunLike.coe_sum,Finset.sum_apply,pairTensor,_root_.mul_apply,
      ContinuousMap.comp_apply,ContinuousMap.fst_apply,ContinuousMap.snd_apply]
    exact sum_congr rfl (fun a _ => mul_comm _ _)
  have hg : geometricArg k (scaledPrior (1/k) u) (x,y)=geometricArg k (scaledPrior (1/k) u) (y,x) := by
    simp only [geometricArg,pairTensor,_root_.smul_apply,_root_.mul_apply,
      ContinuousMap.comp_apply,ContinuousMap.fst_apply,ContinuousMap.snd_apply,mul_comm]
  change entropyMass ((1-compactDot P.P (x,y))/(1-geometricArg k (scaledPrior (1/k) u) (x,y)))=
    entropyMass ((1-compactDot P.P (y,x))/(1-geometricArg k (scaledPrior (1/k) u) (y,x)))
  rw [hz,hg]

private theorem compact_colour_mix_symm (hk : 2≤k) (P : ColourFamily T k) (u : C(T,UnitInterval))
    (μ ν : ProbabilityMeasure T) :
    compactEdgeMixed (compactColourKernel hk P u) μ ν=compactEdgeMixed (compactColourKernel hk P u) ν μ := by
  unfold compactEdgeMixed
  calc
    (∫ z,compactColourKernel hk P u z ∂μ.toMeasure.prod ν.toMeasure) =
      ∫ z,compactColourKernel hk P u z.swap ∂ν.toMeasure.prod μ.toMeasure := (integral_prod_swap _).symm
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall (fun z => compact_colour_kernel_swap hk P u z.2 z.1))

theorem compact_right_max_derivative {f : ℝ → ℝ} {b : ℝ}
    (h : HasDerivWithinAt f b (Set.Icc 0 1) 0)
    (hmax : ∀ᶠ t in 𝓝[>] (0:ℝ),f t≤f 0) : b≤0 := by
  have ht := hasDerivWithinAt_iff_tendsto_slope.mp h
  have hset : Set.Icc (0:ℝ) 1 \ {0}=Set.Ioc 0 1 := by
    ext x
    constructor
    · rintro ⟨⟨ha,hb⟩,hc⟩
      exact ⟨lt_of_le_of_ne ha (Ne.symm hc),hb⟩
    · rintro ⟨ha,hb⟩
      exact ⟨⟨ha.le,hb⟩,ne_of_gt ha⟩
  rw [hset,nhdsWithin_Ioc_eq_nhdsGT (by norm_num : (0:ℝ)<1)] at ht
  apply le_of_tendsto ht
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), t∈Set.Ioi (0:ℝ) := self_mem_nhdsWithin
  filter_upwards [he,hmax] with t ht hm
  have hp : 0<t := ht
  rw [slope_def_field,sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) hp.le

def compactERPotential (hk : 2≤k) (P : ColourFamily T k) (u : C(T,UnitInterval))
    (μ ν : ProbabilityMeasure T) (d t : ℝ) :=
  continuousSelectorPoisson d μ ν (compactStarRead hk P u) t-
    d/2*compactEdgeMixed (compactColourKernel hk P u) (mixPhysical μ ν t) (mixPhysical μ ν t)

theorem actual_compact_ER_stationary (hk : 2≤k) (P : ColourFamily T k) (u : C(T,UnitInterval))
    (μ ν : ProbabilityMeasure T) {d : ℝ} (hd : 0<d)
    (hc : CompactBalance u P.P (reportDifference ν μ))
    (out : (n : ℕ) → (Fin n → T) → T)
    (hp : ∀ n y,scaledPrior (1/k) u (out n y)=compactOldPrior hk u y)
    (hP : ∀ n y a,(P.P a) (out n y)=normalizedLetter (oldWord P.letter y) (some a))
    (hPush : ∀ f : C(T,ℝ),
      (∑' n,poissonMass d n*(∫ y,compactOldRatio hk P u y*f (out n y)
        ∂Measure.pi (fun _ : Fin n => μ.toMeasure))) = ∫ x,f x ∂ν.toMeasure)
    (hsep : ∀ ⦃x y : T⦄, x≠y → ∃ i, reportCoordinate (scaledPrior (1/k) u) P.P i x≠
      reportCoordinate (scaledPrior (1/k) u) P.P i y)
    (hmax : ∀ᶠ t in 𝓝[>] (0:ℝ),
      compactERPotential hk P u μ ν d t≤compactERPotential hk P u μ ν d 0) :
    ν=μ := by
  let K := compactColourKernel hk P u
  have H := (actual_compact_ER_push_variation hk P u μ ν hd.le hc out hp hP hPush).sub
    ((compact_edge_path_derivative K μ ν).const_mul (d/2))
  have he :
    d*(compactEdgeMixed K ν ν-compactEdgeMixed K μ ν) -
      d/2*(compactEdgeMixed K μ ν+compactEdgeMixed K ν μ-2*compactEdgeMixed K μ μ) =
      d*doubleReportDifference ν μ K := by
    simp only [double_report_apply,compactEdgeMixed]
    change d*(compactEdgeMixed K ν ν-compactEdgeMixed K μ ν) -
      d/2*(compactEdgeMixed K μ ν+compactEdgeMixed K ν μ-2*compactEdgeMixed K μ μ) =
      d*(compactEdgeMixed K ν ν+compactEdgeMixed K μ μ-compactEdgeMixed K ν μ-compactEdgeMixed K μ ν)
    rw [compact_colour_mix_symm hk P u μ ν]
    ring
  have hD : HasDerivWithinAt (compactERPotential hk P u μ ν d)
      (d*doubleReportDifference ν μ K) (Set.Icc 0 1) 0 := by
    rw [← he]
    exact H.congr (fun t _ => rfl) rfl
  by_contra hdiff
  have hK : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have hK2 : (2:ℝ)≤k := by exact_mod_cast hk
  have hr : (k:ℝ)*(1/k)*(1/k)<1 := by
     rw [show (k:ℝ)*(1/k)*(1/k)=1/k by field_simp]
     exact (div_lt_iff₀ hK).mpr (by linarith)
  have hPos := actual_compact_edge_strict ν μ k (1/k) hK (by positivity) hr
    u P.P P.nn P.sub hc hsep hdiff
  exact not_le_of_gt (mul_pos hd hPos) (compact_right_max_derivative hD hmax)

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.actual_compact_ER_stationary