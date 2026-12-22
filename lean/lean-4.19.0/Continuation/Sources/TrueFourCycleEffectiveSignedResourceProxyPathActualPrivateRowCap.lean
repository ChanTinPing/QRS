module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualMatrixSupport
public import TrueFourCycleEffectiveSignedResourceProxyPathActualConditionalRowCap
public import TrueFourCyclePrefixSignedGradientNative
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter MeasureTheory Real
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookPrivateCavity.SameM
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology
noncomputable section

/-- The limiting private row has O(√n) mass from the actual prefix degree
gate and the exact shared cutoff identity D=n p². It is the same K as in
the literal rank comparison, not a row of an auxiliary random model. -/
theorem effective_proxy_actual_private_row_mass
    {n r : ℕ} (hn : 12≤n) (h : PrefixTrace (lowerCommonSteps n))
    (hg : degreeGateStrongPrefix n r nativeC4CutA (lowerCommonSteps n) (rawProxyHost n h)) :
    let D := lowerCommonD n
    let g := rawProxyHost n h
    let Γ := rawProxyRefCatalog n h
    ∀ K : C(ClockWindow,(RawProxyEdge n h×RawProxyFace n h)→ℝ),
      EffectiveProxyPrivateData Γ (extendMap K) D →
      ∀ u : Fin n,
      (∑ v : Fin n,effectiveProxyLiveScalarMatrix g (fun e=>Γ.survive (extendMap K) e 1) u v)
        ≤6*Real.sqrt (n:ℝ) := by
  classical
  intro D g Γ K hPr u
  let i := lowerCommonSteps n
  let p := sharedBFLp n i
  let Q := effectiveLinkPhysicalProfile D 1
  have hp : 0<p := native_degree_grid_p_pos hn (le_rfl : i≤lowerCommonSteps n)
  have hN : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn0 : 0<(n:ℝ) := zero_lt_one.trans_le hN
  have hDval : D=sharedBFLD n i := by
    unfold D i
    rw [lowerCommonD_matches_wheelDensity,wheel_completeMass_choose]
    rfl
  have hD : D=(n:ℝ)*p^2 := hDval
  have hD₀ : 0<D := by rw [hD]; positivity
  have hQ : 0≤Q := by unfold Q effectiveLinkPhysicalProfile; positivity
  have hNQ : Q*((n:ℝ)*p)≤Real.sqrt (n:ℝ) := by
    have hS : Real.sqrt (n:ℝ)*Real.sqrt D=(n:ℝ)*p := by
      rw [hD,Real.sqrt_mul hn0.le,Real.sqrt_sq hp.le,←mul_assoc,Real.mul_self_sqrt hn0.le]
    have hQ' : Q*Real.sqrt D≤1 := by
      unfold Q effectiveLinkPhysicalProfile
      rw [one_div,mul_comm]
      have hR : 0<Real.sqrt (1+2*D*1) := Real.sqrt_pos.mpr (by positivity)
      rw [←div_eq_mul_inv]
      exact (div_le_iff₀ hR).mpr (by rw [one_mul]; exact Real.sqrt_le_sqrt (by linarith))
    rw [←hS]
    calc
      _ = Real.sqrt (n:ℝ)*(Q*Real.sqrt D) := by ring
      _ ≤ _ := by simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hQ' (Real.sqrt_nonneg (n:ℝ))
  obtain ⟨hND,_,hGeo⟩ := complete_accepted_geometry hg.1.1.1.2.1
  have hC : Canonical g := fun e he=>(hGeo e he).1
  have hV : ∀ e∈g,e.2<n := fun e he=>(hGeo e he).2
  have hdeg : (degree g u.val:ℝ)≤3*(n:ℝ)*p := by
    have hB : |(degree g u.val:ℝ)-(n:ℝ)*p|≤
        2*(n:ℝ)^(-canonicalBFLError)*((n:ℝ)*p) :=
      (lt_of_not_ge (fun H=>hg.1.1.2.2 ⟨u.val,mem_range.mpr u.isLt,le_rfl,H⟩)).le
    have hx' : (n:ℝ)^(-canonicalBFLError)≤1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN
        (by norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM])
    nlinarith only [(abs_le.mp hB).2,mul_le_mul_of_nonneg_right hx'
      (show 0≤(n:ℝ)*p by positivity)]
  have hM (e : RawProxyEdge n h) : Γ.survive (extendMap K) e 1≤2*Q := by
    obtain ⟨w,hw,ht⟩ := effective_proxy_phase_surj hD₀ (show (1:ℝ)∈Set.Icc (0:ℝ) 1 by simp)
    have H := (hPr.bounds w hw e).2.1
    have hQ' := effective_link_physical_profile_time D w hD₀
    rw [ht] at H hQ'
    exact H.trans (by unfold Q;rw [hQ'];nlinarith only [Real.exp_nonneg (-w)])
  calc
    _ ≤ ∑ v : Fin n,(2*Q)*prefixAdjacency g u v := by
      refine sum_le_sum fun v _=>?_
      by_cases H : u≠v ∧ canonicalEdge u.val v.val∈g
      · simpa only [effectiveProxyLiveScalarMatrix,prefixAdjacency,dite_eq_left H,ite_eq_left H,mul_one]
          using (hM ⟨canonicalEdge u.val v.val,List.mem_toFinset.mpr H.2⟩)
      · simp only [effectiveProxyLiveScalarMatrix,prefixAdjacency,dite_eq_right H,ite_eq_right H,mul_zero,le_refl]
    _ = (2*Q)*(degree g u.val:ℝ) := by rw [←mul_sum,prefixAdjacency_row g hND hC hV u]
    _ ≤ 6*Real.sqrt (n:ℝ) := by
      refine (mul_le_mul_of_nonneg_left hdeg (by positivity)).trans ?_
      nlinarith only [hNQ]

#print axioms effective_proxy_actual_private_row_mass
end
end JSP960.TrueFourCycle
