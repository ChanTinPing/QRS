module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeLongRosterAtLength
public import TrueFourCycleEffectiveSignedResourceProxyPathHalfFactorialAsymptotic
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.PreparedCalibration
open scoped Classical BigOperators Topology
noncomputable section

def effectiveProxyNativeLongRosterStart (n : ℕ) : ℕ :=
  ⌈((2*(300:ℝ)^2+1)/Real.log 2)*(Real.log (n:ℝ))^2⌉₊

set_option maxHeartbeats 10000000 in
/-- Whole actual effective long tail. The same physical prefix,
seed roster, and root mapping are used; all legal long lengths
may be discarded at any polynomial precision before the common
relative field is introduced. This is a bound on the effective
long sector only, not a bound on the native raw transfer. -/
theorem effective_proxy_native_long_roster_discard (B : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ (K : Finset ℕ) (h : PrefixTrace (lowerCommonSteps n)),
      let g := host (physicalCompleteGraph n) h
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
      (∀ k∈K,4*(k+2)≤nativeTerminalDepth n ∧ effectiveProxyNativeLongRosterStart n≤(k+2)/2) →
      ∀ (F : Finset Offer), (∀ T∈F,Eligible g T) →
      ∀ (roots : (T : CutFace F)→Fin 3→{e // e∈faceEdges T.val})
        (t : CutFace F→Fin 3→ℝ), (∀ T j,t T j∈Icc (0:ℝ) 1) →
      let J (k : ℕ) := (univ : Finset (EffectiveProxyLongConeIndex n k g F)).filter
        (effectiveProxyLongConeValid (fun T=>(roots T 0).val))
      (∑ k∈K,∑ x∈J k,|nativeConeCanonicalEffectiveCell n x.1.val x.2.1.val x.2.2.val
        (roots x.1) (t x.1) h|)≤(n:ℝ)^(-B) := by
  have hLog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (1:ℝ)
  filter_upwards [effective_proxy_native_whole_long_roster_at_length,
    effective_proxy_half_factorial_tail_eventually 300 (B+4) (by norm_num),
    native_terminal_integer_bounds,eventually_ge_atTop (24:ℕ),hLog] with
    n hR hTail hInt hN hL
  intro K h g hGood hK F hF roots t ht J
  let D := lowerCommonD n
  let b := paidWindowMass D 1
  let A := K.image (fun k=>k+2)
  let z := 1+128*D*b
  let R := 8*(n:ℝ)^2*(Real.sqrt (1+2*D)+1)
  have hn : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hn₂ : (2:ℝ)≤n := by exact_mod_cast (show 2≤n by omega)
  have hn₂₄ : (24:ℝ)≤n := by exact_mod_cast hN
  have hn₁ : (1:ℝ)≤n := by linarith
  have hD : 0<D := zero_lt_one.trans_le hInt.1
  have hb : 0≤b := by
    unfold b paidWindowMass
    exact div_nonneg (Real.log_nonneg (by nlinarith)) (by positivity)
  have hD' : D≤(n:ℝ)^2 := by
    have hP := Real.rpow_le_rpow_of_exponent_le hn₁
      (show 2*sharedCutEta≤1 by norm_num [sharedCutEta])
    rw [Real.rpow_one] at hP
    have H := hInt.2.1.trans (mul_le_mul_of_nonneg_left hP (by norm_num))
    exact H.trans (by nlinarith only [mul_nonneg hn.le (show 0≤(n:ℝ)-4 by linarith)])
  have hz₀ : 1≤z := by unfold z; nlinarith only [mul_nonneg hD.le hb]
  have hz₁ : z≤300*Real.log (n:ℝ) := by
    have hDD : 1+2*D≤(n:ℝ)^4 := by
      have hS : 4≤(n:ℝ)^2 := by nlinarith only [sq_nonneg ((n:ℝ)-2),hn₂]
      have H := mul_le_mul_of_nonneg_right hS (sq_nonneg (n:ℝ))
      nlinarith only [H,hD',hS]
    have hQ := Real.log_le_log (show 0<(1+2*D) by positivity) hDD
    rw [Real.log_pow] at hQ
    have hZ : z=1+64*Real.log (1+2*D) := by
      unfold z b paidWindowMass
      rw [mul_one]
      field_simp [hD.ne']
      ring
    rw [hZ]
    norm_num at hQ
    change 1 ≤ Real.log (n:ℝ) at hL
    linarith only [hQ,hL]
  have hR₀ : 0≤R := by unfold R; positivity
  have hR₁ : R≤(n:ℝ)^4 := by
    have hS : Real.sqrt (1+2*D)≤2*(n:ℝ) := by
      have hNN : 1+2*D≤(2*(n:ℝ))^2 := by
        have h₀ : 1≤(n:ℝ)^2 := by nlinarith only [sq_nonneg ((n:ℝ)-1),hn₁]
        nlinarith only [hD',h₀]
      exact (Real.sqrt_le_sqrt hNN).trans_eq (Real.sqrt_sq (by positivity))
    calc
      _ ≤ 8*(n:ℝ)^2*(2*(n:ℝ)+1) := mul_le_mul_of_nonneg_left
        (add_le_add_right hS 1) (by positivity)
      _ ≤ (24:ℝ)*(n:ℝ)^3 := by
        have H := mul_le_mul_of_nonneg_left (show 2*(n:ℝ)+1≤3*(n:ℝ) by linarith)
          (show 0≤8*(n:ℝ)^2 by positivity)
        nlinarith only [H]
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hn₂₄ (show 0≤(n:ℝ)^3 by positivity)]
  have hA (L : ℕ) (hL : L∈A) :
      ⌈((2*(300:ℝ)^2+1)/Real.log 2)*(Real.log (n:ℝ))^2⌉₊≤L/2 := by
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hL
    exact (hK k hk).2
  have hSum := hTail A z hz₀ hz₁ hA
  calc
    _ ≤ ∑ k∈K,R*((128*D*b)^(k+2:ℕ)/((((k+2)/2:ℕ).factorial):ℝ)) := by
      apply sum_le_sum
      intro k hk
      have H := hR k h hGood hD (hK k hk).1 F hF roots t ht
      exact H.trans_eq (by unfold R b;ring)
    _ ≤ ∑ k∈K,R*(z^(k+2:ℕ)/((((k+2)/2:ℕ).factorial):ℝ)) := by
      apply sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by unfold z;linarith) _) (by positivity)) hR₀
    _ = R*(∑ L∈A,z^L/((L/2).factorial:ℝ)) := by
      rw [mul_sum]
      unfold A
      rw [sum_image (show Set.InjOn (fun j : ℕ=>j+2) ↑K by intro a _ b _ h; exact Nat.add_right_cancel h)]
    _ ≤ (n:ℝ)^4*(n:ℝ)^(-(B+4)) := mul_le_mul hR₁ hSum
      (sum_nonneg fun _ _=>div_nonneg (pow_nonneg (by linarith) _) (by positivity)) (by positivity)
    _ = _ := by
      rw [←Real.rpow_natCast,←Real.rpow_add hn]
      congr 1
      push_cast
      ring

#print axioms effective_proxy_native_long_roster_discard
end
end JSP960.TrueFourCycle
