module

public import TrueFourCycleDirectGateMixedBudget
public import TrueFourCycleDirectDirtyChordRate
public import BookPrivateCavityDisjointPairCalibration
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookSingleSurvival.OffPathEnvelope
open JSP960.BookSingleSurvival.WitnessMass
noncomputable section

/-- Direct clean charge after clipping the other live rim factors.
The actual prefix edge density and root survival cancel in q*β;
the remaining improvement over n^1.5 comes from log(1+2D)/D. -/
theorem direct_clean_chord_paid_rate
    (N q p D η c U C : ℝ) (L : ℕ) (hL : 1≤L) (hL₁ : L≤4)
    (hN : 1≤N) (hq : 0≤q) (hp : 0≤p) (hc : 0≤c)
    (hη : 0≤η) (hη₁ : η≤3) (hU : 0≤U) (hC : 0≤C)
    (hD : N^(2/10000000000:ℝ)≤D) (hDu : D≤N)
    (hPool : N*q^2≤(11/10:ℝ)*D)
    (hCut : q≤3*N^(-(1:ℝ)/2+1/10000000000))
    (hTerm : p≤c*N^(-(1:ℝ)/2))
    (hCap : U≤C*benchmark D 1) :
    N^4*q^(L+1)*p^(4-L)*U^(L-1)*((1+η)^3*benchmark D 1*timeBudget D) ≤
      (96*C^(L-1)*c^(4-L))*N^(3/2-1/10000000000:ℝ)*Real.log (3*N) := by
  have hn : 0<N := by linarith
  have hD₀ : 0<D := (Real.rpow_pos_of_pos hn _).trans_le hD
  let β := benchmark D 1
  have hβ : 0≤β := (benchmark_pos hD₀.le (by norm_num)).le
  have hβ₂ : β^2=(1+2*D)⁻¹ := by
    dsimp [β]
    rw [benchmark_sq hD₀.le (by norm_num : (0:ℝ)≤1)]
    simp [weight]
  let a := N^(-(1:ℝ)/2)
  have ha : 0<a := Real.rpow_pos_of_pos hn _
  have ha₂ : a^2=N⁻¹ := by
    dsimp [a]
    rw [←Real.rpow_mul_natCast hn.le,show (-(1:ℝ)/2)*(2:ℕ)=(-1:ℝ) by norm_num,
      Real.rpow_neg_one]
  have hQB₂ : (q*β)^2≤a^2 := by
    rw [ha₂,mul_pow,hβ₂]
    have hNum : N*q^2≤1+2*D := hPool.trans (by linarith)
    have hden : 0<1+2*D := by positivity
    have hh : N*q^2/(1+2*D)≤1 := (div_le_iff₀ hden).mpr (by simpa using hNum)
    rw [←div_eq_mul_inv,←one_div]
    exact (le_div_iff₀ hn).mpr (by simpa only [div_mul_eq_mul_div,mul_comm N] using hh)
  have hQB : q*β≤a := (sq_le_sq₀ (mul_nonneg hq hβ) ha.le).mp hQB₂
  have hLog : Real.log (1+2*D)≤Real.log (3*N) := Real.log_le_log (by positivity) (by linarith)
  have hLog0 : 0≤Real.log (3*N) := Real.log_nonneg (by linarith)
  have hTime : timeBudget D≤Real.log (3*N)/(2*N^(2/10000000000:ℝ)) := by
    unfold timeBudget
    calc
      _ ≤ Real.log (3*N)/(2*D) := div_le_div_of_nonneg_right hLog (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left hLog0 (by positivity) (by linarith)
  have hTime0 : 0≤timeBudget D := by
    unfold timeBudget
    exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  have hC3 : (1+η)^3≤64 :=
    (pow_le_pow_left₀ (by positivity) (show 1+η≤4 by linarith) 3).trans_eq (by norm_num)
  have hPow (x : ℝ) (hx : (1:ℕ)≤L) :
      x*x^(L-1)=x^L := by
    rw [←pow_succ',show L-1+1=L by omega]
  calc
    _ ≤ N^4*q^(L+1)*(c*a)^(4-L)*(C*β)^(L-1)*(64*β*timeBudget D) := by
      gcongr
    _ = (64*C^(L-1)*c^(4-L))*(N^4*q*(q*β)^L*a^(4-L)*timeBudget D) := by
      calc
        _ = (64*C^(L-1)*c^(4-L))*
            (N^4*q*q^L*a^(4-L)*(β*β^(L-1))*timeBudget D) := by
          rw [pow_succ q L,mul_pow,mul_pow]
          ring
        _ = _ := by rw [hPow β hL,mul_pow]; ring
    _ ≤ (64*C^(L-1)*c^(4-L))*(N^4*(3*N^(-(1:ℝ)/2+1/10000000000))*
      a^L*a^(4-L)*(Real.log (3*N)/(2*N^(2/10000000000:ℝ)))) := by
      gcongr
    _ = _ := by
      -- a^L*a^(4−L)=a^4=N^-2. Keep the small cutoff exponent explicit.
      have hA : a^L*a^(4-L)=N^(-2:ℝ) := by
        rw [←pow_add,show L+(4-L)=4 by omega]
        dsimp [a]
        rw [←Real.rpow_mul_natCast hn.le]
        norm_num
      rw [mul_assoc (N^4*(3*N^(-(1:ℝ)/2+1/10000000000))) (a^L),hA]
      have hE :
          N^4*N^(-(1:ℝ)/2+1/10000000000)*N^(-2:ℝ)/N^(2/10000000000:ℝ)=
          N^(3/2-1/10000000000:ℝ) := by
        rw [←Real.rpow_natCast N 4,←Real.rpow_add hn,←Real.rpow_add hn,←Real.rpow_sub hn]
        congr 1; norm_num
      rw [←hE]
      ring

#print axioms direct_clean_chord_paid_rate
end
end JSP960.TrueFourCycle
