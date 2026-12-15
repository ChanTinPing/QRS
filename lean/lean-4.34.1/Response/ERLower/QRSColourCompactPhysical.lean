import Response.ERLower.QRSColourCompactEnergy
import Response.ERLower.QRSColourMeasure

open scoped Classical BigOperators
open MeasureTheory Real Finset Response.ER
noncomputable section
namespace Response.ERLower.QRSColour

variable {T A : Type} [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [BorelSpace T]
    [BorelSpace (T×T)] [Fintype A]

def scaledPrior (b : ℝ) (u : C(T,UnitInterval)) : C(T,ℝ) :=
  b • ⟨fun x => (u x:ℝ),continuous_subtype_val.comp u.continuous⟩

omit [CompactSpace T] [MeasurableSpace T] [BorelSpace T] [BorelSpace (T×T)] in
theorem scaled_prior_mem (b : ℝ) (hb : 0≤b) (u : C(T,UnitInterval)) (x : T) :
    0≤scaledPrior b u x ∧ scaledPrior b u x≤b := by
  change 0≤b*(u x:ℝ) ∧ b*(u x:ℝ)≤b
  exact ⟨mul_nonneg hb (u x).property.1,mul_le_of_le_one_right hb (u x).property.2⟩

omit [CompactSpace T] [MeasurableSpace T] [BorelSpace T] [BorelSpace (T×T)] in
theorem scaled_geometric_mem (K b : ℝ) (hK : 0≤K) (hb : 0≤b) (u : C(T,UnitInterval))
    (z : T×T) : 0≤geometricArg K (scaledPrior b u) z ∧
    geometricArg K (scaledPrior b u) z≤K*b*b := by
  simp only [geometricArg,pairTensor,ContinuousMap.smul_apply,ContinuousMap.mul_apply,
    ContinuousMap.comp_apply,ContinuousMap.fst_apply,ContinuousMap.snd_apply,smul_eq_mul]
  obtain ⟨h1,h2⟩ := scaled_prior_mem b hb u z.1
  obtain ⟨h3,h4⟩ := scaled_prior_mem b hb u z.2
  exact ⟨mul_nonneg hK (mul_nonneg h1 h3),by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h2 h4 h3 hb) hK⟩

structure CompactBalance (u : C(T,UnitInterval)) (P : A → C(T,ℝ))
    (δ : C(T,ℝ) →L[ℝ] ℝ) : Prop where
  mass : ∀ g : C(UnitInterval,ℝ), δ (g.comp u)=0
  colour : ∀ (g : C(UnitInterval,ℝ)) a, δ ((g.comp u)*P a)=0

def actualCompactKernel (Z G : C(T×T,ℝ)) (hg : ∀ z,G z<1) : C(T×T,ℝ) where
  toFun z := entropyMass ((1-Z z)/(1-G z))
  continuous_toFun := Real.continuous_mul_log.comp
    ((continuous_const.sub Z.continuous).div (continuous_const.sub G.continuous)
      (fun z => sub_ne_zero.mpr (ne_of_gt (hg z))))

private theorem correction_identity {G Z : ℝ} (h : 1-G≠0) :
    entropyMass ((1-Z)/(1-G)) - (entropyMass (1-Z)+Z)*(1-G)⁻¹ =
      -(log (1-G)/(1-G))+Z*((log (1-G)-1)/(1-G)) := by
  by_cases hZ : 1-Z=0
  · have hZ' : Z=1 := by linarith
    subst Z
    simp only [sub_self,entropyMass,zero_div,zero_mul,zero_add,one_mul]
    simp only [div_eq_mul_inv]
    ring
  · unfold entropyMass
    rw [log_div hZ h]
    simp only [div_eq_mul_inv]
    ring

theorem actual_calibration_cancels (μ ν : ProbabilityMeasure T) (K b : ℝ)
    (hK : 0≤K) (hb : 0≤b) (hr : K*b*b<1)
    (u : C(T,UnitInterval)) (P : A → C(T,ℝ))
    (hc : CompactBalance u P (reportDifference μ ν)) :
    doubleReportDifference μ ν (actualCompactKernel (compactDot P) (geometricArg K (scaledPrior b u))
      (fun z => (scaled_geometric_mem K b hK hb u z).2.trans_lt hr)) =
    gramCharge (doubleReportDifference μ ν) (compactDot P) (geometricArg K (scaledPrior b u))
      (fun z => (scaled_geometric_mem K b hK hb u z).2.trans_lt hr) := by
  let p := scaledPrior b u
  let Z := compactDot P
  let G := geometricArg K p
  have hG (z : T×T) : G z<1 := (scaled_geometric_mem K b hK hb u z).2.trans_lt hr
  let F := actualCompactKernel Z G hG-entropyChart Z*inverseMap G hG
  have H (x : T) : reportDifference μ ν (sectionRead F x)=0 := by
    let B : C(UnitInterval,ℝ) :=
      ⟨fun y => 1-K*p x*(b*(y:ℝ)),continuous_const.sub (continuous_const.mul
          (continuous_const.mul continuous_subtype_val))⟩
    have hb1 (y : UnitInterval) : 0<B y := by
      change 0<1-K*p x*(b*(y:ℝ))
      have hp := scaled_prior_mem b hb u x
      have hy : b*(y:ℝ)≤b := mul_le_of_le_one_right hb y.property.2
      have h := mul_le_mul (mul_le_mul_of_nonneg_left hp.2 hK) hy (mul_nonneg hb y.property.1)
        (mul_nonneg hK hb)
      linarith
    let gL : C(UnitInterval,ℝ) := ⟨fun y => log (B y),
      continuous_iff_continuousAt.mpr (fun y => (continuousAt_log (hb1 y).ne').comp B.continuous.continuousAt)⟩
    let g0 : C(UnitInterval,ℝ) := ⟨fun y => -(gL y/B y),
      (gL.continuous.div B.continuous (fun y => (hb1 y).ne')).neg⟩
    let g1 : C(UnitInterval,ℝ) := ⟨fun y => (gL y-1)/B y,
      (gL.continuous.sub continuous_const).div B.continuous (fun y => (hb1 y).ne')⟩
    have he : sectionRead F x =
        g0.comp u + ∑ a, (P a x) • ((g1.comp u)*P a) := by
      ext y
      have hh := correction_identity (G:=G (x,y)) (Z:=Z (x,y))
        (sub_ne_zero.mpr (ne_of_gt (hG (x,y))))
      change entropyMass ((1-Z (x,y))/(1-G (x,y))) -
        (entropyMass (1-Z (x,y))+Z (x,y))*(1-G (x,y))⁻¹ = _
      rw [hh]
      simp only [ContinuousMap.add_apply,ContinuousMap.comp_apply,ContinuousMap.coe_sum,
        Finset.sum_apply,ContinuousMap.smul_apply,ContinuousMap.mul_apply,smul_eq_mul]
      have hBb : B (u y)=1-G (x,y) := by
        change 1-K*p x*(b*(u y:ℝ))=1-K*(p x*p y)
        change 1-K*p x*(b*(u y:ℝ))=1-K*(p x*(b*(u y:ℝ)))
        ring
      change -(log (1-G (x,y))/(1-G (x,y)))+Z (x,y)*((log (1-G (x,y))-1)/(1-G (x,y))) =
        -(log (B (u y))/B (u y)) + ∑ a,P a x * (((log (B (u y))-1)/B (u y))*P a y)
      rw [hBb]
      congr 1
      simp only [Z,compactDot,ContinuousMap.coe_sum,Finset.sum_apply,pairTensor,ContinuousMap.mul_apply,
        ContinuousMap.comp_apply,ContinuousMap.fst_apply,ContinuousMap.snd_apply,Finset.sum_mul]
      apply sum_congr rfl
      intro a _
      ring
    rw [he]
    simp only [map_add,map_sum,map_smul,hc.mass,hc.colour,smul_zero,sum_const_zero,add_zero]
  exact sub_eq_zero.mp (by
    simpa only [F,map_sub,gramCharge] using double_report_zero_of_section μ ν F H)

theorem actual_compact_edge_positive_moment (μ ν : ProbabilityMeasure T) (K b : ℝ)
    (hK : 0<K) (hb : 0≤b) (hr : K*b*b<1)
    (u : C(T,UnitInterval)) (P : A → C(T,ℝ))
    (hP : ∀ a x,0≤P a x) (hPs : ∀ x, ∑ a,P a x≤1)
    (hc : CompactBalance u P (reportDifference μ ν))
    {j t : ℕ} {w : Fin (j+2) → A}
    (hn : reportDifference μ ν (compactMixedTerm (scaledPrior b u) P t w)≠0) :
    0<doubleReportDifference μ ν (actualCompactKernel (compactDot P) (geometricArg K (scaledPrior b u))
      (fun z => (scaled_geometric_mem K b hK.le hb u z).2.trans_lt hr)) := by
  rw [actual_calibration_cancels μ ν K b hK.le hb hr u P hc]
  apply compact_gram_strict_moment _ _ (report_product_rankOne μ ν) K hK (scaledPrior b u)
    P (K*b*b) (by positivity) hr (scaled_geometric_mem K b hK.le hb u)
  · intro z
    simp only [compactDot,ContinuousMap.coe_sum,Finset.sum_apply,pairTensor,ContinuousMap.mul_apply,
      ContinuousMap.comp_apply,ContinuousMap.fst_apply,ContinuousMap.snd_apply]
    exact dot_unit (fun a => hP a z.1) (fun a => hP a z.2) (hPs z.1) (hPs z.2)
  · exact hn

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.actual_calibration_cancels
#print axioms Response.ERLower.QRSColour.actual_compact_edge_positive_moment