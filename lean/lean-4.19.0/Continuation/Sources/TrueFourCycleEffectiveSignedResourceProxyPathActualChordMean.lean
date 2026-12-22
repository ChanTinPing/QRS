module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualChordCharge
public import TrueFourCycleEffectiveOccupiedChordNative
public import TrueFourCycleEffectiveRelativeCoreBanGrowth
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.SpreadFromGuard
open scoped Classical BigOperators Topology
noncomputable section

def effectiveProxyActualChordEnvelope (N k : ℕ) (G : Graph) : ℝ :=
  (8*(1+2*lowerCommonD N)^129/(lowerCommonD N)^(k+2))*
      effectiveCountChordedWheels N k G

set_option maxHeartbeats 10000000 in
/-- Positive chord charge for every retained length at once. The
growing extra-edge relative spread has a genuine p_H factor. Use the
host's unweighted chorded-wheel count as an envelope, so the bound
is uniform over all horizons and all calibrated common fields,
not just a deterministic-time expectation. -/
theorem effective_proxy_actual_chord_envelope_mean
    {A a : ℝ} (hA : 0≤A) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop,∀ S : Finset ℕ,
      (∀ k∈S,((2*(k+3)+1:ℕ):ℝ)≤A*(Real.log (N:ℝ))^2) →
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (fun G=>∑ k∈S,effectiveProxyActualChordEnvelope N k G)
        (lowerCommonSteps N) 0 (physicalCompleteGraph N)≤(N:ℝ)^(3/5:ℝ) := by
  have hCut := effective_growing_chord_wheel_native_prefix_mean hA ha
  have hGrowth := effective_core_polylog_ban_admitted (v:=1/120) (c:=A+1)
    (by norm_num) (by linarith)
  have hRatio := eventual_const_rpow_absorption (c:=2) (a:=sharedCutEta-1/2) (b:=-49/100)
    (by norm_num [sharedCutEta])
  have hAbs := eventual_const_rpow_absorption (c:=16)
    (a:=(1:ℝ)+130/8000-49/100+1/40) (b:=3/5)
    (by norm_num)
  filter_upwards [hCut,hGrowth,hRatio,hAbs,native_terminal_integer_bounds,
    eventually_ge_atTop (12:ℕ)] with N hCut hGrowth hRatio hAbs hNum hN
  intro S hS
  let D := lowerCommonD N
  let p := lowerCommonP N
  let Y := 1+2*D
  let B := (A+1)*(1+Real.log (N:ℝ))^2
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn₁ : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hD : 0<D := zero_lt_one.trans_le hNum.1
  have hb : 0≤B := by unfold B;positivity
  have hₗ : 0≤Real.log (N:ℝ) := Real.log_nonneg hn₁
  have hL (k : ℕ) (hk : k∈S) : (k:ℝ)+3≤B := by
    have h := hS k hk
    push_cast at h
    have hd : A*(Real.log (N:ℝ))^2≤B := by
      unfold B
      have hm := mul_le_mul_of_nonneg_left
        (show (Real.log (N:ℝ))^2≤(1+Real.log (N:ℝ))^2 by nlinarith) hA
      nlinarith only [hm,sq_nonneg (1+Real.log (N:ℝ))]
    linarith only [h,hd]
  have hCard : (S.card:ℝ)≤B := by
    apply le_trans _ (Nat.floor_le hb)
    have hSub : S⊆Finset.range ⌊B⌋₊ := by
      intro k hk
      apply Finset.mem_range.mpr
      apply Nat.lt_of_succ_le
      apply (Nat.le_floor_iff hb).mpr
      push_cast
      linarith only [hL k hk]
    have hh := Finset.card_le_card hSub
    rw [Finset.card_range] at hh
    exact_mod_cast hh
  have hMoment : (∑ k∈S,((k:ℝ)+3)^2)≤B^3 := by
    calc
      _ ≤ ∑ _k∈S,B^2 := sum_le_sum (fun k hk=>pow_le_pow_left₀ (by positivity) (hL k hk) _)
      _ = (S.card:ℝ)*B^2 := by simp
      _ ≤ _ := by simpa only [pow_succ'] using mul_le_mul_of_nonneg_right hCard (sq_nonneg B)
  have hB : B^3≤(N:ℝ)^(1/40:ℝ) := by
    have H := pow_le_pow_left₀ hb hGrowth 3
    rw [←Real.rpow_mul_natCast hn.le] at H
    convert H using 2; norm_num
  have hp : 0≤p ∧ p≤(N:ℝ)^(-49/100:ℝ) := by
    have hC := integer_cut_polynomial_corridor (eta:=sharedCutEta)
      (by norm_num [sharedCutEta]) (by norm_num [sharedCutEta]) hN
    constructor
    · have hP := hC.1
      exact (show 0≤polynomialTarget sharedCutEta N by unfold polynomialTarget;positivity).trans hP
    · refine hC.2.1.trans ?_
      rw [mul_div_assoc,←Real.rpow_sub hn]
      exact hRatio
  have hp0 := hp.1
  have hp1 := hp.2
  have hY : 0≤Y := by unfold Y;positivity
  have hYD : D*Y^129≤(N:ℝ)^(130/8000:ℝ) := by
    have hP := pow_le_pow_left₀ hY hNum.2.2.2.2.2.2.2.2.2 130
    rw [←Real.rpow_mul_natCast hn.le] at hP
    calc
      _ ≤ Y^130 := by
        rw [show (130:ℕ)=129+1 by norm_num,pow_succ' Y 129]
        exact mul_le_mul_of_nonneg_right (show D≤Y by unfold Y;linarith) (pow_nonneg hY _)
      _ ≤ _ := by convert hP using 2; norm_num
  rw [guardedHostMean_finite_sum]
  have hCell (k : ℕ) (hk : k∈S) :
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (effectiveProxyActualChordEnvelope N k) (lowerCommonSteps N) 0 (physicalCompleteGraph N)
      ≤ (16*Y^129*(N:ℝ)*D*p)*((k:ℝ)+3)^2 := by
    unfold effectiveProxyActualChordEnvelope
    rw [guardedHostMean_mul]
    have h := hCut k (hS k hk)
    have H := mul_le_mul_of_nonneg_left h
      (show 0≤8*Y^129/D^(k+2:ℕ) by positivity)
    refine H.trans_eq ?_
    rw [Nat.cast_add,Nat.cast_ofNat]
    change (8*Y^129/D^(k+2:ℕ))*(2*((k:ℝ)+3)^2*(N:ℝ)*D^(k+3:ℕ)*p)=_
    rw [show k+3=(k+2)+1 by omega,pow_succ D (k+2)]
    generalize Y^129 = y
    field_simp [hD.ne']
    ring
  calc
    _ ≤ ∑ k∈S,(16*Y^129*(N:ℝ)*D*p)*((k:ℝ)+3)^2 := sum_le_sum hCell
    _ = (16*Y^129*(N:ℝ)*D*p)*(∑ k∈S,((k:ℝ)+3)^2) := by rw [mul_sum]
    _ ≤ (16*Y^129*(N:ℝ)*D*p)*(N:ℝ)^(1/40:ℝ) :=
      mul_le_mul_of_nonneg_left (hMoment.trans hB) (by positivity)
    _ = 16*(N:ℝ)*(D*Y^129)*p*(N:ℝ)^(1/40:ℝ) := by ring
    _ ≤ 16*(N:ℝ)*(N:ℝ)^(130/8000:ℝ)*(N:ℝ)^(-49/100:ℝ)*(N:ℝ)^(1/40:ℝ) := by gcongr
    _ ≤ _ := by
      rw [mul_assoc (16:ℝ) (N:ℝ),mul_assoc (16:ℝ),mul_assoc (16:ℝ)]
      conv_lhs => arg 2; arg 1; arg 1; arg 1; rw [←Real.rpow_one (N:ℝ)]
      rw [←Real.rpow_add hn,←Real.rpow_add hn,←Real.rpow_add hn]
      simpa only [sub_eq_add_neg,neg_div] using hAbs

#print axioms effective_proxy_actual_chord_envelope_mean
end
end JSP960.TrueFourCycle
