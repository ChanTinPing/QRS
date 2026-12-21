module

public import Response.Regular.DotOutsideParameters
public import Mathlib.Tactic.Linarith
@[expose] public section

/-! Rate bookkeeping with a genuinely discrete reserve. The only errors from
rounding the number of query steps contribute a bounded multiplicative price. -/

open Real
noncomputable section
namespace Response.Regular.DotOuter

theorem spare_socket_tail_exponent {N T r δ : ℝ} (hδ : 0 < δ)
    (hT : T ≤ (1-δ)*N) (hr : r ≤ δ*N/2) (hN : 0 ≤ N) :
    T*(δ/2)^2/2 - (δ/2)*(N-r-T+1) ≤ -δ^2*N/8 := by
  have tN : T ≤ N := hT.trans (by nlinarith [mul_nonneg hδ.le hN])
  have a : T*(δ/2)^2 ≤ N*(δ/2)^2 := mul_le_mul_of_nonneg_right tN (sq_nonneg _)
  have b : δ*N/2 ≤ N-r-T+1 := by linarith
  have c : (δ/2)*(δ*N/2) ≤ (δ/2)*(N-r-T+1) :=
    mul_le_mul_of_nonneg_left b (by positivity)
  nlinarith only [a,c]

theorem retained_tape_tail_exponent {N T δ p : ℝ} (hδ : 0 < δ)
    (hT : T ≤ (1-δ)*N) (hT0 : 0 ≤ T) (hN : 0 ≤ N)
    (small : 2*p-1 ≤ δ^2/4) :
    T*(2*p-1)+T*δ^2/2-δ*(N-T) ≤ -δ^2*N/4 := by
  have tn : T ≤ N := hT.trans (by nlinarith [mul_nonneg hδ.le hN])
  have pT : T*(2*p-1) ≤ N*(δ^2/4) :=
    (mul_le_mul_of_nonneg_left small hT0).trans (mul_le_mul_of_nonneg_right tn (by positivity))
  have tT := mul_le_mul_of_nonneg_right tn (sq_nonneg δ)
  have free : δ*N ≤ N-T := by linarith
  have gap := mul_le_mul_of_nonneg_left free hδ.le
  nlinarith only [pT,tT,gap]

theorem rounding_does_not_shift_rate {z a q γ n d δ T : ℝ} (hg : 0 < γ)
    (hT : T ≤ (1-δ)*(n*d)) (hT' : (1-δ)*(n*d)-1 ≤ T)
    (ha : log a ≤ 0) (hq : log (dummyWeight q γ) ≤ 0) :
    γ*n*log z - γ*(n*d-T)*log a - T*log (dummyWeight q γ) ≤
      γ*n*reserveRate z a q d δ γ - γ*log a := by
  let θ := (1-δ)*(n*d)-T
  have hp : 0 ≤ θ := by unfold θ; linarith
  have h1 : θ ≤ 1 := by unfold θ; linarith
  have step1 := mul_le_mul_of_nonneg_left hq hp
  have step2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ -γ*log a by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hg.le ha])
  have eq :
      γ*n*log z - γ*(n*d-T)*log a - T*log (dummyWeight q γ) =
        γ*n*reserveRate z a q d δ γ + θ * (log (dummyWeight q γ)-γ*log a) := by
    unfold reserveRate θ
    field_simp; ring
  rw [eq]
  nlinarith only [step1,step2]

#print axioms spare_socket_tail_exponent
#print axioms retained_tape_tail_exponent
#print axioms rounding_does_not_shift_rate
end Response.Regular.DotOuter

