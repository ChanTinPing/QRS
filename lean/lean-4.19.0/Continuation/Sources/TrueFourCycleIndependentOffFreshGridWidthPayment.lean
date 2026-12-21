module

public import TrueFourCycleIndependentOffFreshGridInversePowers
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset
open scoped Classical BigOperators
noncomputable section

/-- The two normalized gradient-pairing terms pay different endpoint
powers. A move-width prefactor K appears once against h^-3/2 and
twice against h^-1. No extra factor equal to the number of prefix
indices is charged. -/
theorem off_fresh_grid_width_payment
    (p : ℕ→ℝ) (J : ℕ) (Δ N κ K : ℝ)
    (hΔ : 0<Δ) (hN : 0<N) (hK : 0≤K)
    (hΔmin : 1/N^2≤Δ)
    (hP : ∀ i≤J,0<p i) (hStep : ∀ i<J,p (i+1)=p i-Δ)
    (hEnd : N^(-1/2+κ)≤p J) :
    let H i := N*(p i)^2
    (∑ i∈range J,(K/(H i*√(H i))+K^2/(H i))) ≤
      K/2*N^(3/2-2*κ)+K^2*N^(3/2-κ) := by
  intro H
  have hS : 0<√N := Real.sqrt_pos.mpr hN
  have hEndP : 0<N^(-1/2+κ) := Real.rpow_pos_of_pos hN _
  have hpJ := hP J le_rfl
  have hp0 := hP 0 (Nat.zero_le _)
  have hGrid := off_fresh_grid_inverse_two_three p J Δ hΔ hP hStep
  have h1 : (∑ i∈range J,1/(p i)^2)≤N^2*(1/p J) := by
    apply hGrid.1.trans
    have hNon : 0≤1/p J := by positivity
    calc
      _ ≤ (1/p J)/Δ := div_le_div_of_nonneg_right (by
        linarith only [show 0≤1/p 0 by positivity]) hΔ.le
      _ ≤ (1/p J)/(1/N^2) := div_le_div_of_nonneg_left hNon (by positivity) hΔmin
      _ = _ := by rw [div_div_eq_mul_div,div_one,mul_comm]
  have h2 : (∑ i∈range J,1/(p i)^3)≤(N^2/2)*(1/(p J)^2) := by
    apply hGrid.2.trans
    have hNon : 0≤1/(p J)^2 := by positivity
    calc
      _ ≤ (1/(p J)^2)/(2*Δ) := div_le_div_of_nonneg_right (by
        linarith only [show 0≤1/(p 0)^2 by positivity]) (by positivity)
      _ ≤ (1/(p J)^2)/(2*(1/N^2)) :=
        div_le_div_of_nonneg_left hNon (by positivity)
          (mul_le_mul_of_nonneg_left hΔmin (by norm_num))
      _ = _ := by field_simp [hN.ne',(hP J le_rfl).ne']; ring
  have hRewrite (i : ℕ) (hi : i∈range J) :
      K/(H i*√(H i))+K^2/H i =
        (K/(N*√N))*(1/(p i)^3)+(K^2/N)*(1/(p i)^2) := by
    have hp := hP i (Finset.mem_range.mp hi).le
    unfold H
    rw [Real.sqrt_mul hN.le,Real.sqrt_sq_eq_abs,abs_of_pos hp]
    field_simp [hN.ne',hS.ne',hp.ne']
    ring
  have hPj := hP J le_rfl
  have hA : 1/p J≤N^(1/2-κ) := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) hEndP hEnd
    rw [one_div,one_div,←Real.rpow_neg hN.le,show -(-1/2+κ)=1/2-κ by ring] at h
    simpa only [one_div] using h
  have hB : 1/(p J)^2≤N^(1-2*κ) := by
    have h := pow_le_pow_left₀ (by positivity : 0≤1/p J) hA 2
    rw [div_pow,one_pow,←Real.rpow_mul_natCast hN.le] at h
    convert h using 2
    push_cast
    ring
  rw [Finset.sum_congr rfl hRewrite,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  have hu := mul_le_mul_of_nonneg_left
    (h2.trans (mul_le_mul_of_nonneg_left hB (by positivity)))
    (show 0≤K/(N*√N) by positivity)
  have hv := mul_le_mul_of_nonneg_left
    (h1.trans (mul_le_mul_of_nonneg_left hA (by positivity)))
    (show 0≤K^2/N by positivity)
  refine (add_le_add hu hv).trans_eq ?_
  have he : K/(N*√N)=K*N^(-(3/2:ℝ)) := by
    rw [Real.sqrt_eq_rpow, div_eq_mul_inv, Real.rpow_neg hN.le,
      show (3/2:ℝ)=1+1/2 by ring, Real.rpow_add hN, Real.rpow_one]
  -- Combine the positive powers only, never a density forecast.
  rw [he]
  have hPowA : N^(-(3/2:ℝ))*(N^2*N^(1-2*κ))=N^(3/2-2*κ) := by
    rw [←Real.rpow_natCast N 2,←Real.rpow_add hN,←Real.rpow_add hN]
    congr 1
    push_cast
    ring
  have hPowB : N^2*N^(1/2-κ)/N=N^(3/2-κ) := by
    rw [←Real.rpow_natCast N 2,←Real.rpow_add hN,
      show (3/2-κ:ℝ) = (2:ℕ) + (1/2-κ) - 1 by push_cast; ring,
      Real.rpow_sub hN, Real.rpow_one]
  calc
    _ = (K/2)*(N^(-(3/2:ℝ))*(N^2*N^(1-2*κ)))+K^2*(N^2*N^(1/2-κ)/N) := by ring
    _ = _ := by rw [hPowA,hPowB]

#print axioms off_fresh_grid_width_payment
end
end JSP960.TrueFourCycle
