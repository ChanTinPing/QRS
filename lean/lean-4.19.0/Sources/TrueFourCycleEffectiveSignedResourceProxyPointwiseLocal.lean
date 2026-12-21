module

public import TrueFourCycleEffectiveSignedResourceProxyCoreInputs
public import TrueFourCycleEffectiveSignedResourceProxySourceUnits
public import TrueFourCycleEffectiveMixedTwoSourceBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory JSP960.BookPrivateCavity
open scoped Classical BigOperators Interval
noncomputable section

variable {E T : Type*} [Fintype E] [Fintype T] [DecidableEq T]

set_option maxHeartbeats 4200000 in
omit [Fintype E] [Fintype T] [DecidableEq T] in
/-- One positive per-seed response estimate yields the local (3)/(4)
interface. It does not supply signed global (5). -/
theorem effective_proxy_local_source_from_pointwise (Γ : Catalog (E:=E) (T:=T))
    {D p : ℝ} (hD : 1≤D) (hp : 0≤p) (hSmall : (2*p)/D≤1/8)
    (hRows : ∀ e,((Γ.offers e).card:ℝ)≤2*D)
    (Ψ : ℝ→ℝ→E→T→ℝ) (C : ℝ→E→T→ℝ)
    (hψ : ∀ e q,Continuous (fun w : ℝ×ℝ=>Ψ w.1 w.2 e q))
    (hC : ∀ e q,Continuous (fun t=>C t e q))
    (hc : ∀ s∈Set.Icc (0:ℝ) 1,∀ e q,|C s e q|≤p/D^2)
    (hA : ∀ u∈Set.Icc 0 (degreeGateNormHorizon D),∀ v∈Set.Icc 0 u,∀ e q,
      |Ψ (effectiveLinkPhysicalTime D u) (effectiveLinkPhysicalTime D v) e q|≤
        (p/D^2)*Real.exp (-u)*(Real.exp (-v))^2*Real.exp (2*u)) :
    EffectiveProxyLocalSource Γ D (6*p) Ψ C := by
  have hd : 0<D := zero_lt_one.trans_le hD
  have hex : ∀ u∈Set.Icc 0 (degreeGateNormHorizon D),Real.exp (2*u)≤1+2*D := by
    intro u hu
    have H := Real.exp_le_exp.mpr (show 2*u≤2*degreeGateNormHorizon D by linarith only [hu.2])
    rwa [effective_proxy_phase_left_exp hd] at H
  have ht (u : ℝ) (hu : u∈Set.Icc 0 (degreeGateNormHorizon D)) : effectiveLinkPhysicalTime D u∈Set.Icc (0:ℝ) 1 :=
    effective_proxy_phase_in_closed_unit hd hu
  refine ⟨hψ,hC,?_,?_,?_,?_⟩
  · intro t ht₀ s hs₀ e q
    obtain ⟨u,hu,rfl⟩ := effective_proxy_phase_surj hd ht₀
    obtain ⟨v,hv,hEq⟩ := effective_proxy_phase_surj hd ⟨hs₀.1,hs₀.2.trans (ht u hu).2⟩
    have hvu : v≤u := by
      have hm : StrictMono (effectiveLinkPhysicalTime D) := by
        intro a b hab
        unfold effectiveLinkPhysicalTime
        exact div_lt_div_of_pos_right (sub_lt_sub_right (Real.exp_lt_exp.mpr (by linarith)) _) (by positivity)
      exact hm.le_iff_le.mp (hEq ▸ hs₀.2)
    rw [←hEq]
    have H := hA u hu v ⟨hv.1,hvu⟩ e q
    refine H.trans (le_trans ?_ hSmall)
    -- Retain one exp(-u), so exp(2u) costs only exp u ≲D.
    have hQv : (Real.exp (-v))^2≤1 := pow_le_one₀ (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (by linarith only [hv.1]))
    have he : Real.exp (-u)*Real.exp (2*u)=Real.exp u := by rw [←Real.exp_add]; congr 1; ring
    have hU : Real.exp u≤2*D := by
      have h2 : Real.exp (2*u)=(Real.exp u)^2 := by rw [sq,←Real.exp_add]; congr 1; ring
      have hT := hex u hu
      rw [h2] at hT
      apply le_of_not_gt
      intro hlt
      have hV := mul_self_lt_mul_self (show 0≤2*D by positivity) hlt
      nlinarith only [hV,hT,hD,mul_nonneg hd.le (show 0≤D-1 by linarith)]
    calc
      _ = (p/D^2)*Real.exp u*(Real.exp (-v))^2 := by
        rw [←he]; ring
      _ ≤ (p/D^2)*Real.exp u := mul_le_of_le_one_right (by positivity) hQv
      _ ≤ _ := (mul_le_mul_of_nonneg_left hU (by positivity : 0≤p/D^2)).trans_eq (by field_simp [hd.ne']; ring)
  · intro t h e q
    exact (hc t h e q).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · intro u hu e q
    let K := fun s=>|Ψ (effectiveLinkPhysicalTime D u) s e q|
    have hKC : Continuous K := ((hψ e q).comp (continuous_const.prodMk continuous_id)).abs
    have H := effective_mixed_two_source_normalized_budget (A:=p/D^3) hd hu.1 K (fun _=>0)
      hKC continuous_const (fun v hv=>by
        simp only [mul_zero,add_zero]
        exact (hA u hu v hv e q).trans_eq (by field_simp [hd.ne']; ring))
    simp only [mul_zero,add_zero] at H
    rw [intervalIntegral.integral_div] at H
    have HX : (∫ s in (0:ℝ)..effectiveLinkPhysicalTime D u,K s)/Real.exp (-u) ≤
        (p/D^3)*Real.exp (2*u)*u := by
      have H' := mul_le_mul_of_nonneg_right H hd.le
      convert H' using 1 <;> field_simp [hd.ne',Real.exp_ne_zero] <;> ring
    have he : Real.exp (2*u)*u≤Real.exp (3*u) := by
      have H := Real.add_one_le_exp u
      have h := mul_le_mul_of_nonneg_left (show u≤Real.exp u by linarith) (Real.exp_nonneg (2*u))
      rw [←Real.exp_add,show 2*u+u=3*u by ring] at h
      exact h
    exact (HX.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he (by positivity))).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity)) (Real.exp_nonneg _))
  · intro u hu L hL e
    let Q := Real.exp (-u)
    let t := effectiveLinkPhysicalTime D u
    have hQ : 0<Q := Real.exp_pos _
    have hR (q : T) : |Ψ t t e q+L e q*C t e q|≤3*p*Q/D^2 := by
      have hl : |L e q*C t e q|≤(2*Q)*(p/D^2) := by
        rw [abs_mul,abs_of_nonneg (hL e q).1]
        exact mul_le_mul (hL e q).2 (hc t (ht u hu) e q) (abs_nonneg _) (by positivity)
      refine (abs_add_le _ _).trans ((add_le_add (hA u hu u ⟨hu.1,le_rfl⟩ e q) hl).trans_eq ?_)
      · have hs := effective_proxy_phase_square u
        change Real.exp (2*u)*Q^2=1 at hs
        change (p/D^2)*Q*Q^2*Real.exp (2*u)+(2*Q)*(p/D^2)=_
        calc
          _ = (p/D^2)*Q*(Real.exp (2*u)*Q^2)+(2*Q)*(p/D^2) := by ring
          _ = _ := by rw [hs]; ring
    have hS := (sum_le_sum (s:=Γ.offers e) (fun q _=>hR q)).trans
      (by
        simp only [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hRows e) (by positivity))
    have H := div_le_div_of_nonneg_right hS (by positivity : 0≤D*Q^3)
    refine H.trans ?_
    have hE : (2*D*(3*p*Q/D^2))/(D*Q^3)=(6*p/D^2)*Real.exp (2*u) := by
      have hh := effective_proxy_phase_square u
      change Real.exp (2*u)*Q^2=1 at hh
      field_simp [hd.ne',hQ.ne']
      calc
        _ = (6*p*D^3*Q)*(1:ℝ) := by ring
        _ = (6*p*D^3*Q)*(Real.exp (2*u)*Q^2) := by rw [hh]
        _ = _ := by ring
    rw [hE]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hu.1])) (by positivity)

#print axioms effective_proxy_local_source_from_pointwise

end
end JSP960.TrueFourCycle
