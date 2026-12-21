module

public import Response.SATSign.FaceHighDualCells
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset Filter
open Response.ER (UnitInterval Law)
open Response.SAT

theorem actualPairMoment (Γ : ChannelLaw) (s t : ℕ) :
    (∫ u:Input,(1-u.1.val)^t*(1-u.2.val)^s ∂(pushPair avoid_cont Γ Γ).toMeasure)=
      (mixed Γ s t)^2 := by
  let f (u : Input) := (1-u.1.val)^t*(1-u.2.val)^s
  have hf : Continuous f := by unfold f; fun_prop
  change (∫ u,f u ∂(coupled Γ Γ).map (pairWith avoid))=_
  rw [integral_map_of_stronglyMeasurable (pair_cont avoid_cont).measurable hf.measurable.stronglyMeasurable]
  have hE (u : Input×Input) : f (pairWith avoid u)=mono s t u.1*mono s t u.2 := by
    simp only [f,pairWith,avoid,stay,sub_sub_cancel,mono,mul_pow]
    ring
  simp only [hE,coupled,integral_prod_mul,mixed,pow_two]

theorem actualPriorPairMoment (P : Law) (s : ℕ) :
    (∫ u:UnitInterval,(1-u.val)^s ∂(pushScalar avoid_cont P P).toMeasure)=
      (lawMoment P s)^2 := by
  let f (a : UnitInterval) := (1-a.val)^s
  have hf : Continuous f := by unfold f; fun_prop
  change (∫ u,f u ∂(independent P P).map (Function.uncurry avoid))=_
  rw [integral_map_of_stronglyMeasurable avoid_cont.measurable hf.measurable.stronglyMeasurable]
  simp only [f,Function.uncurry,avoid,stay,sub_sub_cancel,mul_pow,independent,lawMoment,pow_two]
  exact integral_prod_mul (f:=fun a:UnitInterval=>a.val^s) (g:=fun a:UnitInterval=>a.val^s)

/-- The scaled Hellinger retention loss of the real warning pair. Scaling
R is fixed by the certificate, and is normally 2d. -/
noncomputable def actualWarningPressure (R : ℝ) (Γ : ChannelLaw) : ℝ :=
  ∫ u:Input,highPressure R (1-u.1.val)*(Real.sqrt u.2.val-u.2.val)
          ∂(pushPair avoid_cont Γ Γ).toMeasure

theorem actualPrice_decomp {ι : Type*} (I : Finset ι) (g : ι→ℝ) (n t : ι→ℕ) (R : ℝ)
    {prior : Law} {Γ : ChannelLaw} (hCal : Calibrated prior Γ) (hr : Regular prior) :
    (∫ u,actualPriceRaw I g n t R u ∂(pushPair avoid_cont Γ Γ).toMeasure)
      = actualWarningPressure R Γ+∑ i∈I,g i*(mixed Γ (n i+1) (t i))^2 := by
  let μ := (pushPair avoid_cont Γ Γ).toMeasure
  let f (u : Input) := highPressure R (1-u.1.val)*(Real.sqrt u.2.val-u.2.val)
  let g' (i : ι) (u : Input) := g i*((1-u.1.val)^t i*(1-u.2.val)^(n i+1))
  have hG (i : ι) : Integrable (g' i) μ := compact_int (by unfold g'; fun_prop)
  have hF : Integrable f μ := by
    have h := actualPriceRaw_int (∅ : Finset ι) g n t R
      (hCal.push hCal avoid_cont avoid_affine) (pairInv_push hr).1 (positive_avoid hr)
    have he : actualPriceRaw (∅ : Finset ι) g n t R=f := by
      funext u
      simp only [actualPriceRaw,highRaw,sum_empty,add_zero,sub_sub_cancel,f]
    rwa [he] at h
  have hR (u : Input) : actualPriceRaw I g n t R u=f u+∑ i∈I,g' i u := by
    unfold actualPriceRaw highRaw f
    simp only [sub_sub_cancel]
    congr 1
    exact sum_congr rfl fun i _=>by unfold g'; ring
  simp only [hR]
  change (∫ u,f u+∑ i∈I,g' i u ∂μ) = actualWarningPressure R Γ+_
  rw [integral_add hF (integrable_finsetSum I fun i _=>hG i),integral_finsetSum _ (fun i _=>hG i)]
  change actualWarningPressure R Γ+_ = _
  congr 1
  apply sum_congr rfl
  intro i _
  unfold g'
  rw [integral_const_mul]
  exact congrArg (g i*·) (actualPairMoment Γ _ _)

theorem actualPrior_priceBracket {κ : Type*} (J : Finset κ) (w lo hi : κ→ℝ) (d : κ→ℕ)
    (P : Law) {ε U : ℝ} (hε : 0≤ε)
    (hM : ∀ i∈J,(lawMoment P (d i+1))^2 ∈ Icc (lo i) (hi i))
    (h1 : (lawMoment P 1)^2≤U) :
    (∫ a:UnitInterval,(1-a.val)*(highPoly J w d (1-a.val)+ε) ∂(pushScalar avoid_cont P P).toMeasure)
      ≤ε*U+∑ i∈J,max (w i*lo i) (w i*hi i) := by
  let V (a : UnitInterval) := 1-a.val
  let F (a : UnitInterval) := V a*(highPoly J w d (V a)+ε)
  have hV : Continuous V := by unfold V; fun_prop
  have hF : Continuous F := by
    unfold F highPoly
    exact hV.mul ((continuous_finsetSum _ fun i _=>continuous_const.mul (hV.pow _)).add continuous_const)
  apply highMesh_momentBracket J w lo hi d V hε (compact_int hV)
    (fun i _=>compact_int (hV.pow _)) ?_ ?_ F (compact_int hF) (Eventually.of_forall fun _=>le_rfl)
  · intro i hi'
    rw [actualPriorPairMoment]
    exact hM i hi'
  · simpa only [pow_one,V] using (actualPriorPairMoment P 1).trans_le h1

#print axioms actualPrice_decomp
#print axioms actualPrior_priceBracket

end Response.SATSign
