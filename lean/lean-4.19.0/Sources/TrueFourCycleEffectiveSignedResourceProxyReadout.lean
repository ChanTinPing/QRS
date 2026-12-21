module

public import TrueFourCycleEffectiveSignedResourceProxyPicard
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Metric
open scoped Classical NNReal
noncomputable section

variable {I T : Type*} [Fintype I] [Fintype T]

abbrev EffectiveProxyState (I T : Type*) := (I→ℝ) × (I→T→ℝ)

def effectiveProxyMovingRoot (m : ℝ→I→ℝ) (ρ : ℝ) (t : ℝ)
    (X : EffectiveProxyState I T) (e : I) : ℝ :=
  effectiveProxyClip ((1-ρ)*m t e) ((1+ρ)*m t e) (X.1 e)

def effectiveProxyMovingHistory (J : ℝ→I→T→ℝ) (ρ : ℝ) (t : ℝ)
    (X : EffectiveProxyState I T) (e : I) (q : T) : ℝ :=
  effectiveProxyClip (J t e q-ρ) (J t e q+ρ) (X.2 e q)

def effectiveProxyMovingOmitted (m : ℝ→I→ℝ) (J P K : ℝ→I→T→ℝ) (ρ t : ℝ)
    (X : EffectiveProxyState I T) (e : I) (q : T) : ℝ :=
  (effectiveProxyMovingRoot m ρ t X e+P t e q)/(1-effectiveProxyMovingHistory J ρ t X e q-K t e q)

theorem effective_proxy_root_clip_diff (m : ℝ→I→ℝ) (ρ t : ℝ)
    (X Y : EffectiveProxyState I T) (e : I) :
    |effectiveProxyMovingRoot m ρ t X e-effectiveProxyMovingRoot m ρ t Y e|≤‖X-Y‖ := by
  have h := (lipschitzWith_iff_dist_le_mul.mp
    (effective_proxy_clip_lipschitz ((1-ρ)*m t e) ((1+ρ)*m t e))) (X.1 e) (Y.1 e)
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at h
  have hP : |X.1 e-Y.1 e|≤‖X.1-Y.1‖ := by
    simpa only [Real.norm_eq_abs,Pi.sub_apply] using (norm_le_pi_norm (X.1-Y.1) e)
  exact h.trans (hP.trans (show ‖X.1-Y.1‖≤‖X-Y‖ from le_max_left _ _))

theorem effective_proxy_history_clip_diff (J : ℝ→I→T→ℝ) (ρ t : ℝ)
    (X Y : EffectiveProxyState I T) (e : I) (q : T) :
    |effectiveProxyMovingHistory J ρ t X e q-effectiveProxyMovingHistory J ρ t Y e q|≤‖X-Y‖ := by
  have h := (lipschitzWith_iff_dist_le_mul.mp
    (effective_proxy_clip_lipschitz (J t e q-ρ) (J t e q+ρ))) (X.2 e q) (Y.2 e q)
  simp only [Real.dist_eq,NNReal.coe_one,one_mul] at h
  calc
    _ ≤ |X.2 e q-Y.2 e q| := h
    _ ≤ ‖(X.2-Y.2) e‖ := by
      simpa only [Real.norm_eq_abs,Pi.sub_apply] using norm_le_pi_norm ((X.2-Y.2) e) q
    _ ≤ ‖X.2-Y.2‖ := norm_le_pi_norm (X.2-Y.2) e
    _ ≤ ‖X-Y‖ := le_max_right _ _

theorem effective_proxy_omitted_clipped_cap_lip (m : ℝ→I→ℝ) (J P K : ℝ→I→T→ℝ)
    {ρ t A : ℝ} (hρ : 0≤ρ) (hρ₁ : ρ≤1) (hA : 0≤A)
    (X Y : EffectiveProxyState I T) (e : I) (q : T)
    (hm : 0 ≤ m t e) (hNum : (1+ρ)*m t e+|P t e q|≤A)
    (hDen : J t e q+ρ+K t e q≤1/2) :
    |effectiveProxyMovingOmitted m J P K ρ t X e q|≤2*A ∧
      |effectiveProxyMovingOmitted m J P K ρ t X e q-effectiveProxyMovingOmitted m J P K ρ t Y e q|
        ≤(2+4*A)*‖X-Y‖ := by
  have hN (V : EffectiveProxyState I T) :
      |effectiveProxyMovingRoot m ρ t V e+P t e q|≤A := by
    have hLR : (1-ρ)*m t e≤(1+ρ)*m t e := mul_le_mul_of_nonneg_right (by linarith) hm
    obtain ⟨hL,hR⟩ := effective_proxy_clip_bounds (x:=V.1 e) hLR
    have hPos : 0≤effectiveProxyMovingRoot m ρ t V e := (mul_nonneg (sub_nonneg.mpr hρ₁) hm).trans hL
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hPos]; exact (add_le_add_right hR _).trans hNum)
  have hD (V : EffectiveProxyState I T) : 1/2≤1-effectiveProxyMovingHistory J ρ t V e q-K t e q := by
    obtain ⟨_,hR⟩ := effective_proxy_clip_bounds (x:=V.2 e q)
      (show J t e q-ρ≤J t e q+ρ by linarith)
    change effectiveProxyMovingHistory J ρ t V e q≤J t e q+ρ at hR
    linarith only [hDen,hR]
  constructor
  · unfold effectiveProxyMovingOmitted
    have hp : 0<1-effectiveProxyMovingHistory J ρ t X e q-K t e q := by linarith only [hD X]
    rw [abs_div,abs_of_pos hp]
    have HH := mul_le_mul_of_nonneg_left (hD X) (show 0≤2*A by positivity)
    exact (div_le_iff₀ hp).mpr ((hN X).trans (by nlinarith only [HH]))
  · unfold effectiveProxyMovingOmitted
    have H := effective_proxy_clip_division_lipschitz (a:=effectiveProxyMovingRoot m ρ t X e+P t e q)
      (hD X) (hD Y) hA (hN Y)
    have hN' : |effectiveProxyMovingRoot m ρ t X e+P t e q-(effectiveProxyMovingRoot m ρ t Y e+P t e q)|≤‖X-Y‖ := by
      rw [show effectiveProxyMovingRoot m ρ t X e+P t e q-(effectiveProxyMovingRoot m ρ t Y e+P t e q)
          = effectiveProxyMovingRoot m ρ t X e-effectiveProxyMovingRoot m ρ t Y e by ring]
      exact effective_proxy_root_clip_diff m ρ t X Y e
    have hD' : |(1-effectiveProxyMovingHistory J ρ t X e q-K t e q)-
        (1-effectiveProxyMovingHistory J ρ t Y e q-K t e q)|≤‖X-Y‖ := by
      rw [show (1-effectiveProxyMovingHistory J ρ t X e q-K t e q)-
          (1-effectiveProxyMovingHistory J ρ t Y e q-K t e q)=
          effectiveProxyMovingHistory J ρ t Y e q-effectiveProxyMovingHistory J ρ t X e q by ring,
        abs_sub_comm]
      exact effective_proxy_history_clip_diff J ρ t X Y e q
    exact H.trans ((add_le_add (mul_le_mul_of_nonneg_left hN' (by norm_num))
      (mul_le_mul_of_nonneg_left hD' (by positivity))).trans_eq (by ring))

omit [Fintype I] [Fintype T] in
theorem effective_proxy_omitted_clipped_time_cont (m : ℝ→I→ℝ) (J P K : ℝ→I→T→ℝ)
    {ρ S : ℝ} (hρ : 0≤ρ) (X : EffectiveProxyState I T) (e : I) (q : T)
    (hm : ContinuousOn (fun t=>m t e) (Icc 0 S)) (hJ : ContinuousOn (fun t=>J t e q) (Icc 0 S))
    (hP : ContinuousOn (fun t=>P t e q) (Icc 0 S))
    (hK : ContinuousOn (fun t=>K t e q) (Icc 0 S))
    (hDen : ∀ t∈Icc 0 S,J t e q+ρ+K t e q≤1/2) :
    ContinuousOn (fun t=>effectiveProxyMovingOmitted m J P K ρ t X e q) (Icc 0 S) := by
  have hCr : ContinuousOn (fun t=>effectiveProxyMovingRoot m ρ t X e) (Icc 0 S) := by
    unfold effectiveProxyMovingRoot effectiveProxyClip
    exact continuous_max.comp_continuousOn ((continuousOn_const.mul hm).prodMk
      (continuous_min.comp_continuousOn ((continuousOn_const.mul hm).prodMk continuousOn_const)))
  have hCi : ContinuousOn (fun t=>effectiveProxyMovingHistory J ρ t X e q) (Icc 0 S) := by
    unfold effectiveProxyMovingHistory effectiveProxyClip
    exact continuous_max.comp_continuousOn ((hJ.sub continuousOn_const).prodMk
      (continuous_min.comp_continuousOn ((hJ.add continuousOn_const).prodMk continuousOn_const)))
  exact (hCr.add hP).div ((continuousOn_const.sub hCi).sub hK) (fun t ht=>by
    have H := (effective_proxy_clip_bounds (x:=X.2 e q)
      (show J t e q-ρ≤J t e q+ρ by linarith)).2
    change effectiveProxyMovingHistory J ρ t X e q≤J t e q+ρ at H
    have h : 0<1-effectiveProxyMovingHistory J ρ t X e q-K t e q := by linarith only [hDen t ht,H]
    exact h.ne')

#print axioms effective_proxy_omitted_clipped_cap_lip
#print axioms effective_proxy_omitted_clipped_time_cont
end
end JSP960.TrueFourCycle
