module

public import TrueFourCycleNativeTerminalRate
public import TrueFourCycleDepthStrength
@[expose] public section

/-! Scalar payment for discarding long cores after summing the signed
logical coordinates of a cell to an endpoint covariance. The inputs
are one decreasing run of floor(L/3) named clocks and the true
annealed core-roster factor (n p^2)^(L-1). -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookJointSurvival.Timeline Filter
open scoped Topology BigOperators
noncomputable section

set_option maxHeartbeats 8000000 in
theorem eventually_native_long_core_covariance_scalar (A : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ p : ℝ,0≤p → (n:ℝ)*p^2≤2*lowerCommonD n →
      let q := nativeTerminalDepth n
      (∑ L∈(Finset.range (2*q+1)).filter (fun L=>q<4*L),
        4*((n:ℝ)*p^2)^(L-1)/((L/3).factorial:ℝ))≤(n:ℝ)^(-A) := by
  let γ : ℝ := 1/20000
  let β : ℝ := 1/1000000
  have hScale := eventual_const_rpow_absorption (c:=48) (a:=γ) (b:=nativeTerminalTheta)
    (by norm_num [γ,nativeTerminalTheta])
  have hD := eventual_const_rpow_absorption (c:=8) (a:=2*sharedCutEta) (b:=β)
    (by norm_num [β,sharedCutEta])
  have hQ := tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop (show 0<nativeTerminalTheta by norm_num [nativeTerminalTheta])).eventually_ge_atTop
      (max 100 (1000000*(|A|+3))))
  have hAux := eventual_const_rpow_absorption (c:=4) (a:=2*β) (b:=(1:ℝ))
    (by norm_num [β])
  filter_upwards [hScale,hD,hQ,hAux,native_terminal_integer_bounds,eventually_ge_atTop (1:ℕ)] with
    n hScale hD hQ hAux hX hn
  intro p hp hp' q
  let N := (n:ℝ)
  let H := N*p^2
  let E := N^β
  have hN : 1≤N := by
    change (1:ℝ)≤(n:ℝ)
    exact_mod_cast hn
  have hN₀ : 0<N := lt_of_lt_of_le zero_lt_one hN
  have hE : 1≤E := Real.one_le_rpow hN (by norm_num [β])
  have hHE : H≤E := hp'.trans ((mul_le_mul_of_nonneg_left hX.2.1 (by norm_num : (0:ℝ)≤2)).trans
    (show 2*(4*N^(2*sharedCutEta))≤E by linarith only [hD]))
  have hBig : (max 100 (1000000*(|A|+3)) : ℝ)≤(q:ℝ) :=
    hQ.trans (Nat.le_ceil _)
  have hq100 : 100≤q := by exact_mod_cast (le_trans (le_max_left _ _) hBig)
  let S := (Finset.range (2*q+1)).filter (fun L=>q<4*L)
  have hPoint (L : ℕ) (hL : L∈S) :
      4*H^(L-1)/((L/3).factorial:ℝ)≤N^(-(A+1)) := by
    obtain ⟨_,hLo⟩ := Finset.mem_filter.mp hL
    let d := L/3
    have hd₀ : 0<d := by dsimp [d]; omega
    have hd₁ : L-1≤3*d+2 := by dsimp [d]; omega
    have hLong : q≤16*d := by dsimp [d]; omega
    have hLongR : (q:ℝ)≤16*(d:ℝ) := by exact_mod_cast hLong
    have hRaw : 3*(1:ℝ)*N^γ≤(d:ℝ) := by
      have he : 48*N^γ≤(q:ℝ) := hScale.trans (Nat.le_ceil _)
      linarith only [he,hLongR]
    have hBalance : (A+1)+1≤(γ-(3:ℕ)*β)*(d:ℝ) := by
      have hdLarge := le_trans (le_max_right (100:ℝ) (1000000*(|A|+3))) hBig
      norm_num [γ,β] at ⊢
      linarith only [hdLarge,hLongR,le_abs_self A,abs_nonneg A]
    have hBound := raw_tail_pays_effective_multiplicity (B:=1) (β:=β) (γ:=γ)
      (A:=A+1) (P:=1) (K:=3) hN zero_le_one hd₀ hRaw hBalance
    have hPow : H^(L-1)≤E^(3*d+2) :=
      (pow_le_pow_left₀ (by positivity) hHE _).trans (pow_le_pow_right₀ hE hd₁)
    calc
      _≤4*E^(3*d+2)/(d.factorial:ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by norm_num)) (by positivity)
      _=(4*E^2)*E^(3*d)*(1^d/(d.factorial:ℝ)) := by rw [pow_add,one_pow]; ring
      _≤N^(1:ℝ)*E^(3*d)*(1^d/(d.factorial:ℝ)) := by
        have he : 4*E^2≤N^(1:ℝ) := by
          unfold E
          rw [←Real.rpow_mul_natCast hN₀.le]
          push_cast
          rw [mul_comm β (2:ℝ)]
          exact hAux
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity)
      _≤_ := hBound
  have hCount : (S.card:ℝ)≤N^(1:ℝ) := by
    have hS : S.card≤2*q+1 := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have hR : (S.card:ℝ)≤2*(q:ℝ)+1 := by exact_mod_cast hS
    exact hR.trans (hX.2.2.2.2.2.2.2.2.1.trans
      (Real.rpow_le_rpow_of_exponent_le hN (by norm_num)))
  calc
    _≤∑ L∈S,N^(-(A+1)) := Finset.sum_le_sum hPoint
    _=(S.card:ℝ)*N^(-(A+1)) := by simp [nsmul_eq_mul]
    _≤N^(1:ℝ)*N^(-(A+1)) := mul_le_mul_of_nonneg_right hCount (by positivity)
    _=N^(-A) := by rw [←Real.rpow_add hN₀]; congr 1; ring

/- A union over a linear number of outside banks in each short core,
including their actual spread-weighted multiplicity. The bound has
room for any fixed-power loss in the eventual normalization. -/
set_option maxHeartbeats 10000000 in
theorem eventually_native_short_core_private_raw_scalar (A : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ p : ℝ,0≤p → (n:ℝ)*p^2≤2*lowerCommonD n →
      let q := nativeTerminalDepth n
      let row := sharedUpperRows n
      (∑ L∈(Finset.range (2*q+1)).filter (fun L=>4*L≤q),
        (2*(L:ℝ)+2)*((n:ℝ)*p^2)^(L-1)) *
        ((3*(row:ℝ))^(q/2)/((q/2).factorial:ℝ)) ≤ (n:ℝ)^(-A) := by
  let γ : ℝ := 1/20000
  let β : ℝ := 1/1000000
  have hScale := eventual_const_rpow_absorption (c:=324) (a:=2*sharedCutEta+γ)
    (b:=nativeTerminalTheta) (by norm_num [γ,sharedCutEta,nativeTerminalTheta])
  have hD := eventual_const_rpow_absorption (c:=8) (a:=2*sharedCutEta) (b:=β)
    (by norm_num [β,sharedCutEta])
  have hQ := tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop (show 0<nativeTerminalTheta by norm_num [nativeTerminalTheta])).eventually_ge_atTop
      (max 100 (1000000*(|A|+3))))
  have hScale' := eventual_const_rpow_absorption (c:=4) (a:=(1/4000:ℝ)) (b:=(1:ℝ)) (by norm_num)
  filter_upwards [hScale,hD,hQ,hScale',native_terminal_integer_bounds,eventually_ge_atTop (1:ℕ)] with
    n hScale hD hQ hScale' hX hn
  intro p hp hp' q row
  let N := (n:ℝ)
  let H := N*p^2
  let E := N^β
  let d := q/2
  let B := 3*(row:ℝ)
  have hN : 1≤N := by
    change (1:ℝ)≤(n:ℝ)
    exact_mod_cast hn
  have hN₀ : 0<N := lt_of_lt_of_le zero_lt_one hN
  have hE : 1≤E := Real.one_le_rpow hN (by norm_num [β])
  have hHE : H≤E := hp'.trans ((mul_le_mul_of_nonneg_left hX.2.1 (by norm_num : (0:ℝ)≤2)).trans
    (show 2*(4*N^(2*sharedCutEta))≤E by linarith only [hD]))
  have hBig : (max 100 (1000000*(|A|+3)) : ℝ)≤(q:ℝ) := hQ.trans (Nat.le_ceil _)
  have hq100 : 100≤q := by exact_mod_cast (le_trans (le_max_left _ _) hBig)
  have hd : 0<d := by dsimp [d]; omega
  have hqD : (q:ℝ)≤3*(d:ℝ) := by exact_mod_cast (show q≤3*d from by dsimp [d]; omega)
  have hB : B≤36*N^(2*sharedCutEta) := by
    have hR : (row:ℝ)≤3*lowerCommonD n := hX.2.2.2.2.1
    dsimp [B]
    linarith only [hR,hX.2.1]
  have hRaw : 3*B*N^γ≤(d:ℝ) := by
    have hS : 324*N^(2*sharedCutEta+γ)≤(q:ℝ) := hScale.trans (Nat.le_ceil _)
    have hW := mul_le_mul_of_nonneg_right hB (show 0≤N^γ by positivity)
    rw [show 36*N^(2*sharedCutEta)*N^γ=36*N^(2*sharedCutEta+γ) by
      rw [mul_assoc,←Real.rpow_add hN₀]] at hW
    linarith only [hS,hW,hqD]
  have hBalance : A+1≤(γ-(1:ℕ)*β)*(d:ℝ) := by
    have hdLarge := le_trans (le_max_right (100:ℝ) (1000000*(|A|+3))) hBig
    norm_num [γ,β] at ⊢
    linarith only [hdLarge,hqD,le_abs_self A,abs_nonneg A]
  have hTail := raw_tail_pays_effective_multiplicity (B:=B) (β:=β) (γ:=γ)
    (A:=A) (P:=1) (K:=1) hN (by positivity) hd hRaw hBalance
  let S := (Finset.range (2*q+1)).filter (fun L=>4*L≤q)
  have hSum : (∑ L∈S,(2*(L:ℝ)+2)*H^(L-1))≤N^(1:ℝ)*E^d := by
    have hP (L : ℕ) (hL : L∈S) : (2*(L:ℝ)+2)*H^(L-1)≤(2*(q:ℝ)+2)*E^d := by
      obtain ⟨_,hLo⟩ := Finset.mem_filter.mp hL
      have hLq : (L:ℝ)≤q := by exact_mod_cast (show L≤q from by omega)
      have hLe : L-1≤d := by dsimp [d]; omega
      exact mul_le_mul (by linarith)
        ((pow_le_pow_left₀ (by positivity) hHE _).trans (pow_le_pow_right₀ hE hLe))
        (by positivity) (by positivity)
    have hCount : (S.card:ℝ)≤2*(q:ℝ)+1 := by
      have hCnt : S.card≤2*q+1 := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
      exact_mod_cast hCnt
    have hq : 2*(q:ℝ)+1≤N^(1/8000:ℝ) := hX.2.2.2.2.2.2.2.2.1
    have hq' : 2*(q:ℝ)+2≤2*N^(1/8000:ℝ) := by
      linarith only [hq,Real.one_le_rpow hN (show 0≤(1/8000:ℝ) by norm_num)]
    have hProd : ((S.card:ℝ)*(2*(q:ℝ)+2))≤N^(1:ℝ) := by
      calc
        _≤(N^(1/8000:ℝ))*(2*N^(1/8000:ℝ)) :=
          mul_le_mul (hCount.trans hq) hq' (by positivity) (by positivity)
        _≤4*N^(1/4000:ℝ) := by
          rw [mul_left_comm,←Real.rpow_add hN₀,show (1/8000:ℝ)+(1/8000)=1/4000 by norm_num]
          linarith only [show 0≤N^(1/4000:ℝ) by positivity]
        _≤_ := hScale'
    calc
      _≤∑ L∈S,(2*(q:ℝ)+2)*E^d := Finset.sum_le_sum hP
      _=((S.card:ℝ)*(2*(q:ℝ)+2))*E^d := by simp [nsmul_eq_mul,mul_assoc]
      _≤_ := mul_le_mul_of_nonneg_right hProd (by positivity)
  refine (mul_le_mul_of_nonneg_right hSum (show 0≤B^d/(d.factorial:ℝ) by positivity)).trans ?_
  simpa using hTail

end
end JSP960.TrueFourCycle
