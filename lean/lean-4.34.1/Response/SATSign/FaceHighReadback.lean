module

public import Response.SATSign.FaceHighWarningCoeff
@[expose] public section

namespace Response.SATSign
open MeasureTheory Finset Set Filter Topology
open Response.ER (UnitInterval Law)
open Response.SAT

noncomputable def highBlueResidual (j : ℕ) (p : ℝ) (u : Input) : ℝ :=
  u.2.val*((1-u.2.val)^j-p)

/-- Opposite-arm scalar resolvent reads out exactly the joint excess
against the pre-existing reference row. Crucially, the signed test
inside the integral is not assumed pointwise positive; only the row
coefficients are nonnegative. -/
theorem highBlue_overlap_readback (P : ChannelLaw) (Q : Law) (j : ℕ) {p : ℝ}
    (hp : p∈Icc (0:ℝ) 1) (hQ : ∀ᵐ b ∂Q.toMeasure,0<b.val)
    (hcal : ∀ t,highWarningRow P.toMeasure highArmPosterior highArmPrior 0 t=
      ∫ b:UnitInterval,b.val*(1-b.val)^t ∂Q.toMeasure)
    (hrow : ∀ t,p*highWarningRow P.toMeasure highArmPosterior highArmPrior 0 t≤
      highWarningRow P.toMeasure highArmPosterior highArmPrior j t) :
    HasSum (fun t=>(highWarningRow P.toMeasure highArmPosterior highArmPrior j t-
      p*highWarningRow P.toMeasure highArmPosterior highArmPrior 0 t)*
      highWarningRow P.toMeasure highArmPosterior highArmPrior 0 t)
      (∫ u:Input×UnitInterval,highBlueResidual j p u.1*highOppRead u.2 u.1.1 ∂P.toMeasure.prod Q.toMeasure) := by
  let M := P.toMeasure.prod Q.toMeasure
  let A (u : Input) := highBlueResidual j p u
  let B (t : ℕ) (b : UnitInterval) := b.val*(1-b.val)^t
  let R (t : ℕ) (u : Input) := A u*(1-u.1.val)^t
  let f (t : ℕ) (u : Input×UnitInterval) := R t u.1*B t u.2
  let F (n : ℕ) (u : Input×UnitInterval) := ∑ t∈range n,f t u
  have hRc (t : ℕ) : Continuous (R t) := by unfold R A highBlueResidual; fun_prop
  have hBc (t : ℕ) : Continuous (B t) := by unfold B; fun_prop
  have hFc (n : ℕ) : Continuous (F n) := by
    unfold F
    exact continuous_finsetSum _ (fun t _=> ((hRc t).comp continuous_fst).mul ((hBc t).comp continuous_snd))
  have hMul (u : Input×UnitInterval) (n : ℕ) : F n u=(A u.1*u.2.val)*
      ∑ t∈range n,((1-u.1.1.val)*(1-u.2.val))^t := by
    unfold F f R B
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _=>by rw [mul_pow]; ring
  have hPr (u : Input×UnitInterval) : 0≤(1-u.1.1.val)*(1-u.2.val) :=
    (warning_mul_mem u.1.1.property u.2.property).1
  have hPr' (u : Input×UnitInterval) (hu : 0<u.2.val) : (1-u.1.1.val)*(1-u.2.val)<1 :=
    warning_mul_lt u.1.1.property u.2.property (warning_surv_sum_pos u.1.1.property u.2.property (.inr hu))
  have hAn (u : Input) : |A u|≤1 := by
    have hQ' : 1-u.2.val∈Icc (0:ℝ) 1 := ⟨sub_nonneg.2 u.2.property.2,sub_le_self _ u.2.property.1⟩
    have hA' : |(1-u.2.val)^j-p|≤1 := abs_le.2 ⟨by
      linarith only [pow_nonneg hQ'.1 j,hp.2],by
      linarith only [pow_le_one₀ hQ'.1 hQ'.2 (n:=j),hp.1]⟩
    unfold A highBlueResidual
    rw [abs_mul,abs_of_nonneg u.2.property.1]
    exact (mul_le_of_le_one_right u.2.property.1 hA').trans u.2.property.2
  have hBound (n : ℕ) : ∀ᵐ u ∂M,‖F n u‖≤1 := by
    have hPos : ∀ᵐ u : Input×UnitInterval ∂M,0<u.2.val :=
       (Measure.quasiMeasurePreserving_snd (μ:=P.toMeasure) (ν:=Q.toMeasure)).ae hQ
    filter_upwards [hPos] with u hu
    let s := (1-u.1.1.val)*(1-u.2.val)
    have hSN : 0≤∑ t∈range n,s^t := Finset.sum_nonneg fun _ _=>pow_nonneg (hPr u) _
    have hSb := warning_geometric_sum_bound (hPr u) (hPr' u hu) n
    rw [hMul,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg u.2.property.1,abs_of_nonneg hSN]
    have hB := mul_le_mul_of_nonneg_left hSb (mul_nonneg (abs_nonneg (A u.1)) u.2.property.1)
    refine hB.trans ?_
    have hE : 1-s=u.2.val+u.1.1.val*(1-u.2.val) := by unfold s; ring
    rw [mul_assoc]
    have he : (u.2.val*(1/(1-s)))=highOppRead u.2 u.1.1 := by rw [hE]; unfold highOppRead; ring
    change |A u.1| *(u.2.val*(1/(1-s)))≤1
    rw [he]
    exact (mul_le_of_le_one_right (abs_nonneg (A u.1)) (highOppRead_le_one u.2 u.1.1)).trans (hAn u.1)
  have hLim : ∀ᵐ u ∂M,Tendsto (fun n=>F n u) atTop (𝓝 (A u.1*highOppRead u.2 u.1.1)) := by
    have hPos : ∀ᵐ u : Input×UnitInterval ∂M,0<u.2.val :=
       (Measure.quasiMeasurePreserving_snd (μ:=P.toMeasure) (ν:=Q.toMeasure)).ae hQ
    filter_upwards [hPos] with u hu
    let s := (1-u.1.1.val)*(1-u.2.val)
    have hs := hasSum_geometric_of_lt_one (hPr u) (hPr' u hu)
    have hL := hs.tendsto_sum_nat.const_mul (A u.1*u.2.val)
    have hE : 1-s=u.2.val+u.1.1.val*(1-u.2.val) := by unfold s; ring
    simp only [hMul]
    convert hL using 2
    rw [hE]
    unfold highOppRead
    ring
  have hDC := tendsto_integral_of_dominated_convergence (fun _=>1)
    (fun n=>(hFc n).aestronglyMeasurable) (integrable_const (μ:=M) _) hBound hLim
  have he (t : ℕ) : (∫ u,R t u ∂P.toMeasure)=
      highWarningRow P.toMeasure highArmPosterior highArmPrior j t-
      p*highWarningRow P.toMeasure highArmPosterior highArmPrior 0 t := by
    let a (u : Input) := u.2.val*(1-u.2.val)^j*(1-u.1.val)^t
    let b (u : Input) := u.2.val*(1-u.1.val)^t
    have hA : Integrable a P.toMeasure := compact_int (by unfold a; fun_prop)
    have hB : Integrable b P.toMeasure := compact_int (by unfold b; fun_prop)
    have hh (u : Input) : R t u=a u-p*b u := by unfold R A a b highBlueResidual; ring
    simp only [hh]
    rw [integral_sub hA (hB.const_mul _),integral_const_mul]
    simp only [a,b,highWarningRow,highArmPrior,highArmPosterior,pow_zero,mul_one]
  have hE (n : ℕ) : (∫ u,F n u ∂M)=∑ t∈range n,
      (highWarningRow P.toMeasure highArmPosterior highArmPrior j t-
      p*highWarningRow P.toMeasure highArmPosterior highArmPrior 0 t)*
      highWarningRow P.toMeasure highArmPosterior highArmPrior 0 t := by
    unfold F
    rw [integral_finsetSum _ (fun t _=>(compact_int (hRc t)).mul_prod (compact_int (hBc t)))]
    apply Finset.sum_congr rfl
    intro t _
    rw [integral_prod_mul (R t) (B t),he,hcal]
  simp only [hE] at hDC
  have hNN (t : ℕ) : 0≤highWarningRow P.toMeasure highArmPosterior highArmPrior 0 t := by
    rw [hcal]
    exact integral_nonneg fun b=>mul_nonneg b.property.1 (pow_nonneg (sub_nonneg.2 b.property.2) _)
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun t=>mul_nonneg (sub_nonneg.2 (hrow t)) (hNN t)) _).2 hDC

end Response.SATSign
