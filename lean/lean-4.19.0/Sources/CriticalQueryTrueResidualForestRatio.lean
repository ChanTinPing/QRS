module

public import CriticalQueryTrueResidualForestOdds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
noncomputable section

/-- The graph-local forest insertion/deletion comparison. Hom count
estimates feed only the explicit logarithmic shape errors from the two
forests in their *same* exterior hole. The hole-density error cancels
exactly for a same-edge-count swap. -/
theorem forest_shared_ratio_log_exact
    (N D q C scale₁ scale₂ : ℝ) (j e₁ e₂ : ℕ)
    (hN : 0<N) (hD : 0<D) (hq : 0<q) (hC : 0<C)
    (hs₁ : 0<scale₁) (hs₂ : 0<scale₂) (he₁ : e₁≤j) (he₂ : e₂≤j) :
    let P₁ := C*N^(j-e₁)*D^e₁*scale₁/q^e₁
    let P₂ := C*N^(j-e₂)*D^e₂*scale₂/q^e₂
    Real.log (P₂/P₁)=((e₂:ℝ)-e₁)*Real.log (D/(N*q)) + (Real.log scale₂-Real.log scale₁) := by
  dsimp only
  rw [Real.log_div (by positivity : 0<C*N^(j-e₂)*D^e₂*scale₂/q^e₂).ne'
    (by positivity : 0<C*N^(j-e₁)*D^e₁*scale₁/q^e₁).ne']
  rw [Real.log_div (by positivity : 0<C*N^(j-e₂)*D^e₂*scale₂).ne' (by positivity : 0<q^e₂).ne',
    Real.log_div (by positivity : 0<C*N^(j-e₁)*D^e₁*scale₁).ne' (by positivity : 0<q^e₁).ne',
    Real.log_div hD.ne' (by positivity : 0<N*q).ne',Real.log_mul hN.ne' hq.ne']
  rw [Real.log_mul (by positivity : 0<C*N^(j-e₂)*D^e₂).ne' hs₂.ne',
    Real.log_mul (by positivity : 0<C*N^(j-e₁)*D^e₁).ne' hs₁.ne',
    Real.log_mul (by positivity : 0<C*N^(j-e₂)).ne' (by positivity : 0<D^e₂).ne',
    Real.log_mul (by positivity : 0<C*N^(j-e₁)).ne' (by positivity : 0<D^e₁).ne',
    Real.log_mul hC.ne' (by positivity : 0<N^(j-e₂)).ne',
    Real.log_mul hC.ne' (by positivity : 0<N^(j-e₁)).ne']
  simp only [Real.log_pow,Nat.cast_sub he₁,Nat.cast_sub he₂]
  ring

theorem forest_shared_ratio_log_bound
    (N D q C scale₁ scale₂ : ℝ) (j e₁ e₂ : ℕ)
    (hN : 0<N) (hD : 0<D) (hq : 0<q) (hC : 0<C)
    (hs₁ : 0<scale₁) (hs₂ : 0<scale₂) (he₁ : e₁≤j) (he₂ : e₂≤j)
    (shape₁ shape₂ : ℝ) (h₁ : |Real.log scale₁|≤shape₁) (h₂ : |Real.log scale₂|≤shape₂) :
    let P₁ := C*N^(j-e₁)*D^e₁*scale₁/q^e₁
    let P₂ := C*N^(j-e₂)*D^e₂*scale₂/q^e₂
    |Real.log (P₂/P₁)|≤shape₁+shape₂+|((e₂:ℝ)-e₁)| * |Real.log (D/(N*q))| := by
  dsimp only
  rw [forest_shared_ratio_log_exact N D q C scale₁ scale₂ j e₁ e₂ hN hD hq hC hs₁ hs₂ he₁ he₂]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have hS := (abs_sub_le (Real.log scale₂) 0 (Real.log scale₁))
  rw [sub_zero,zero_sub,abs_neg] at hS
  linarith only [hS,h₁,h₂]

end
end JSP960.CriticalQuery.FixedSample
