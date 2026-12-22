module

public import TrueFourCycleEffectiveSignedResourceProxyNativeClipped
public import TrueFourCycleEffectiveSignedResourceProxyActualPrivate
public import TrueFourCycleEffectiveSignedResourceProxyPhaseChart
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory JSP960.BookPrivateCavity
open scoped Interval BigOperators
noncomputable section

variable {E T : Type*} [Fintype E] [Fintype T] [DecidableEq T]

/-- Local, maximum-coordinate envelope (3)–(4). This structure does
not require or imply the global signed and mixed forcing arrays (5)–(6). -/
structure EffectiveProxyLocalSource (Γ : Catalog (E:=E) (T:=T))
    (D p : ℝ) (Ψ : ℝ→ℝ→E→T→ℝ) (C : ℝ→E→T→ℝ) : Prop where
  ψCont : ∀ e q,Continuous (fun w : ℝ×ℝ=>Ψ w.1 w.2 e q)
  cCont : ∀ e q,Continuous (fun t=>C t e q)
  ψCap : ∀ t∈Set.Icc (0:ℝ) 1,∀ s∈Set.Icc 0 t,∀ e q,|Ψ t s e q|≤1/8
  cCap : ∀ s∈Set.Icc (0:ℝ) 1,∀ e q,|C s e q|≤p/D^2
  mixed : ∀ u∈Set.Icc 0 (degreeGateNormHorizon D),∀ e q,
    let t := effectiveLinkPhysicalTime D u
    (∫ s in (0:ℝ)..t, |Ψ t s e q|)/Real.exp (-u)≤(p/D^3)*Real.exp (3*u)
  row : ∀ u∈Set.Icc 0 (degreeGateNormHorizon D),∀ L : E→T→ℝ,
    (∀ e q,0≤L e q ∧ L e q≤2*Real.exp (-u)) →
    ∀ e, let t := effectiveLinkPhysicalTime D u
      (∑ q∈Γ.offers e,|Ψ t t e q+L e q*C t e q|)/(D*(Real.exp (-u))^3)≤(p/D^2)*Real.exp (3*u)

omit [Fintype E] [Fintype T] [DecidableEq T] in
theorem effective_proxy_local_mixed_slot (Ψ : ℝ→ℝ→E→T→ℝ)
    (e : E) (q : T) {t u A : ℝ} (ht : 0≤t)
       (hS : (∫ s in (0:ℝ)..t,|Ψ t s e q|)/Real.exp (-u)≤A) :
    |effectiveProxyMixedSource Ψ t e q|/Real.exp (-u)≤A := by
  have H : |effectiveProxyMixedSource Ψ t e q|≤∫ s in (0:ℝ)..t,|Ψ t s e q| :=
    intervalIntegral.abs_integral_le_integral_abs ht
  exact (div_le_div_of_nonneg_right H (Real.exp_nonneg _)).trans hS

/-- Sufficient bounds for the readout caps; uses the exact phase endpoint
and loses no extra power of D. -/
theorem effective_proxy_mix_clip_budget {D p ρ u t m P K : ℝ}
    (hD : 768≤D) (hp : 0≤p) (hρ : 0≤ρ)
    (hu : u∈Set.Icc 0 (degreeGateNormHorizon D))
    (ht : t≤1) (hm : Real.exp (-u)/2≤ m)
    (hSmall : 144*p≤Real.sqrt D*ρ)
    (hP : |P|/Real.exp (-u)≤(p/D^3)*Real.exp (3*u))
    (hK : |K|≤t*(p/D^2)) :
    |P|/m≤ρ/16 ∧ |K|≤ρ/16 := by
  have hd : 0<D := by linarith
  have hQ := Real.exp_pos (-u)
  have hm' : 0 < m := (by positivity : 0<Real.exp (-u)/2).trans_le hm
  have hSQ := Real.sqrt_pos.mpr hd
  have hph : Real.exp (3*u)≤6*D*Real.sqrt D :=
    (Real.exp_le_exp.mpr (show 3*u≤3*degreeGateNormHorizon D by linarith only [hu.2])).trans
      (effective_proxy_phase_cubic_cap (by linarith))
  have hF : |P|/m≤2*((p/D^3)*Real.exp (3*u)) := by
    have hA : Real.exp (-u)/m≤2 := (div_le_iff₀ hm').mpr (by linarith)
    have hRatio : |P|/m=(Real.exp (-u)/m)*(|P|/Real.exp (-u)) := by
      field_simp [hm'.ne',hQ.ne']
    rw [hRatio]
    exact mul_le_mul hA hP (by positivity) (by norm_num)
  have hPY : 2*(p/D^3)*(6*D*Real.sqrt D)≤ρ/16 := by
    have H : 2*(p/D^3)*(6*D*Real.sqrt D)=12*p/(D*Real.sqrt D) := by
      field_simp [hd.ne',hSQ.ne']
      have Hb := Real.sq_sqrt hd.le
      linear_combination 12*p*Hb
    rw [H]
    apply (div_le_iff₀ (mul_pos hd hSQ)).mpr
    have H₁ := mul_le_mul_of_nonneg_right (show (192:ℝ)≤D by linarith)
      (mul_nonneg hSQ.le hρ)
    nlinarith only [H₁,hSmall,hp]
  refine ⟨hF.trans ?_,?_⟩
  · rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_left hph (by positivity)).trans hPY
  · have hF' : |K|≤p/D^2 := hK.trans (mul_le_of_le_one_left (by positivity) ht)
    have H : 16*p≤ρ*D^2 := by
      have hA : Real.sqrt D≤D^2 := by
        have hB : Real.sqrt D≤D := by
          by_contra! H
          have hh := mul_self_lt_mul_self hd.le H
          nlinarith only [hh,Real.sq_sqrt hd.le,hD,mul_nonneg hd.le (show 0≤D-1 by linarith)]
        nlinarith only [hB,mul_nonneg hd.le (show 0≤D-1 by linarith)]
      have H := mul_le_mul_of_nonneg_left hA hρ
      nlinarith only [H,hSmall,hp]
    exact hF'.trans ((div_le_iff₀ (by positivity)).mpr (by nlinarith only [H]))

#print axioms effective_proxy_mix_clip_budget
end
end JSP960.TrueFourCycle
