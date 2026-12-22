module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualConditionalDegreeTail
public import TerminalDegreePhysicalRows
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter MeasureTheory JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology
noncomputable section

def effectiveProxyActualConditionalMatrix (n : ℕ) (h : PrefixTrace (lowerCommonSteps n))
    (u v : Fin n) : ℝ :=
  mean (suffixLaw (physicalCompleteOffers n) (rawProxyHost n h))
    (fun w=>pind (u≠v ∧ canonicalEdge u.val v.val∈
      suffixTerminal (physicalCompleteOffers n) (rawProxyHost n h) w))

/-- Conditional row mass of the actual probability matrix is precisely
conditional expected terminal degree, not degree of a sampled proxy. -/
theorem effective_proxy_actual_conditional_row_exact (n : ℕ)
    (h : PrefixTrace (lowerCommonSteps n)) (u : Fin n)
    (hND : (rawProxyHost n h).Nodup) (hSort : Canonical (rawProxyHost n h))
    (hBound : ∀ e∈rawProxyHost n h,e.2<n) :
    (∑ v : Fin n,effectiveProxyActualConditionalMatrix n h u v) =
      mean (suffixLaw (physicalCompleteOffers n) (rawProxyHost n h))
        (fun w=>(degree (suffixTerminal (physicalCompleteOffers n) (rawProxyHost n h) w) u.val:ℝ)) := by
  classical
  let A := physicalCompleteOffers n
  let G := rawProxyHost n h
  let P := suffixLaw A G
  let H (w : SuffixRanks A G) := suffixTerminal A G w
  let F (v : Fin n) (w : SuffixRanks A G) := pind (u≠v ∧ canonicalEdge u.val v.val∈H w)
  have hRow (w : SuffixRanks A G) : (∑ v : Fin n,F v w)=(degree (H w) u.val:ℝ) := by
    have hN : (H w).Nodup := scan_nodup _ _ hND
    have hS : Canonical (H w) := fun e he=>hSort e (mem_of_mem_scan _ _ he)
    have hF : ∀ e∈H w,e.2<n := fun e he=>hBound e (mem_of_mem_scan _ _ he)
    rw [←degree_physical_row_exact (H w) hN hS hF u]
    let S := degreeSite (degreePhysicalGraph n (H w)) u
    have hM (v : Fin n) : F v w=pind (v∈S) := by
      unfold F S
      rw [degree_physical_site_iff]
      simp only [canonicalEdge,edge,List.mem_toFinset]
    have hSet : Finset.univ.filter (fun v : Fin n => v∈S) = S := by
      ext v
      simp
    change (∑ v : Fin n,F v w) = (S.card:ℝ)
    calc
      _ = ∑ v : Fin n,if v∈S then (1:ℝ) else 0 := by
        refine Finset.sum_congr rfl fun v _=>?_
        rw [hM]
        by_cases hv : v∈S <;> simp [pind,hv]
      _ = _ := by rw [Finset.sum_boole,hSet]
  change (∑ v : Fin n,mean P (F v))=_
  unfold mean
  calc
    _ = ∑ w∈P.outcomes,∑ v : Fin n,P.weight w*F v w := sum_comm
    _ = _ := by simp only [←mul_sum,hRow]; rfl

/-- A small conditional suffix failure probability buys a deterministic
row cap on every actual vertex at once. -/
theorem effective_proxy_actual_conditional_row_cap :
    ∀ᶠ n : ℕ in atTop,∀ h : PrefixTrace (lowerCommonSteps n),
      (rawProxyHost n h).Nodup→Canonical (rawProxyHost n h) →
      (∀ e∈rawProxyHost n h,e.2<n) →
      effectiveProxyConditionalDegreeFailure n h≤(n:ℝ)^(-2:ℝ) →
      ∀ u : Fin n,(∑ v : Fin n,effectiveProxyActualConditionalMatrix n h u v)≤3*Real.sqrt (n:ℝ) := by
  classical
  have hCast := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  have hδ := ((tendsto_rpow_neg_atTop terminalUniformDegreeExponent_pos).comp hCast).const_mul (8:ℝ)
  simp only [mul_zero] at hδ
  filter_upwards [hδ.eventually_le_const (by norm_num : (0:ℝ)<1),
    eventually_ge_atTop (1:ℕ)] with n hδ hn
  intro h hND hSort hBound hBad u
  rw [effective_proxy_actual_conditional_row_exact n h u hND hSort hBound]
  let A := physicalCompleteOffers n
  let G := rawProxyHost n h
  let P := suffixLaw A G
  let H (w : SuffixRanks A G) := suffixTerminal A G w
  let z := 8*(n:ℝ)^(-terminalUniformDegreeExponent)
  let d := nativeDegreeScale n
  let q (w : SuffixRanks A G) := nativeTerminalDegreeBad n ((1-z)*d) ((1+z)*d) (H w)
  change z ≤ 1 at hδ
  have hN : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := zero_lt_one.trans_le hN
  have hS : d≤Real.sqrt (n:ℝ) := Real.sqrt_le_sqrt (by linarith)
  have hd : 0≤d := Real.sqrt_nonneg _
  have hFull (w : SuffixRanks A G) : (degree (H w) u.val:ℝ)≤n := by
    have hND' : (H w).Nodup := scan_nodup _ _ hND
    have hS' : Canonical (H w) := fun e he=>hSort e (mem_of_mem_scan _ _ he)
    have hF : ∀ e∈H w,e.2<n := fun e he=>hBound e (mem_of_mem_scan _ _ he)
    rw [←degree_physical_row_exact (H w) hND' hS' hF u]
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hDeg (w : SuffixRanks A G) :
      (degree (H w) u.val:ℝ)≤2*Real.sqrt (n:ℝ)+(n:ℝ)*bit (q w) := by
    by_cases hb : q w=true
    · simp only [hb,bit,ite_true,mul_one]
      linarith only [hFull w,Real.sqrt_nonneg (n:ℝ)]
    · have hU : (degree (H w) u.val:ℝ)< (1+z)*d := lt_of_not_ge fun H₀=>
        hb ((t4ClassicalBit_iff _).mpr ⟨u,Or.inr H₀⟩)
      have hUp : (1+z)*d≤2*Real.sqrt (n:ℝ) :=
        (mul_le_mul_of_nonneg_right (show 1+z≤2 by linarith) hd).trans
          (mul_le_mul_of_nonneg_left hS (by norm_num))
      have hf : q w=false := Bool.eq_false_iff.mpr hb
      simpa only [hf,bit,Bool.false_eq_true,ite_false,mul_zero,add_zero] using hU.le.trans hUp
  have H' : mean P (fun w=>(degree (H w) u.val:ℝ))≤
      2*Real.sqrt (n:ℝ)+(n:ℝ)*effectiveProxyConditionalDegreeFailure n h := by
    unfold mean effectiveProxyConditionalDegreeFailure prob
    change (∑ w∈P.outcomes,P.weight w*(degree (H w) u.val:ℝ))≤
      2*Real.sqrt (n:ℝ)+(n:ℝ)*(∑ w∈P.outcomes,P.weight w*bit (q w))
    calc
      _ ≤ ∑ w∈P.outcomes,P.weight w*(2*Real.sqrt (n:ℝ)+(n:ℝ)*bit (q w)) :=
        sum_le_sum fun w hw=>mul_le_mul_of_nonneg_left (hDeg w) (P.weight_nonneg w hw)
      _ = _ := by
        simp_rw [mul_add,sum_add_distrib,mul_left_comm _ (n:ℝ),←mul_sum,←sum_mul,P.total,one_mul]
  have hnq : (n:ℝ)*effectiveProxyConditionalDegreeFailure n h≤1 := by
    refine (mul_le_mul_of_nonneg_left hBad hn0.le).trans ?_
    calc
      _ = (n:ℝ)^(-1:ℝ) := by
        calc
          _ = (n:ℝ)^(1:ℝ)*(n:ℝ)^(-2:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [←Real.rpow_add hn0]; norm_num
      _ ≤ _ := by rw [Real.rpow_neg hn0.le,Real.rpow_one];exact inv_le_one_of_one_le₀ hN
  have hS₁ : 1≤Real.sqrt (n:ℝ) := by rw [←Real.sqrt_one]; exact Real.sqrt_le_sqrt hN
  exact H'.trans (by linarith only [hnq,hS₁])

#print axioms effective_proxy_actual_conditional_row_exact
#print axioms effective_proxy_actual_conditional_row_cap
end
end JSP960.TrueFourCycle
