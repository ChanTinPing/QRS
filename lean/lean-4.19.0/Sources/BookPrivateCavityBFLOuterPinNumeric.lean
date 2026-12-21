module

public import BookPrivateCavityBFLOuterScale
public import BookPrivateCavityBFLTriangleActual
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics JSP960.RemovalTerminalLaw
open scoped Topology

theorem eventually_outer_pin_numeric (M k : ℕ) (hM : 3≤M) (q : ℝ) :
    ∃ j : ℕ, ∀ᶠ N : ℝ in atTop, ∀ (S p E : ℝ),
      0≤S → S≤N^2 → 0≤p → p≤(k:ℝ)*N^2 → E≤5+(j*k:ℕ) →
      S*p*Real.exp ((j*k:ℕ)*E)*(1/N^(1/(6*(M:ℝ))))^j ≤ (1/2)*N^(-q) := by
  let b := 1/(6*(M:ℝ))
  have hM0 : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hb : 0<b := by dsimp [b]; positivity
  obtain ⟨j,hj⟩ := exists_nat_ge ((q+5)/b)
  have hJ : q+5≤b*j := by
    rw [mul_comm]
    exact (div_le_iff₀ hb).mp hj
  let R : ℝ := (k:ℝ)*Real.exp ((j*k:ℕ)*(5+(j*k:ℕ):ℝ))
  have hR : 0≤R := by dsimp [R]; positivity
  refine ⟨j,?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (2*R))] with N hN S p E hS hS1 hp hp1 hE
  have hN1 : 1≤N := (le_max_left _ _).trans hN
  have hN0 : 0<N := by linarith
  have hNR : 2*R≤N := (le_max_right _ _).trans hN
  have hEA : ((1/N^b)^j)=N^(-b*j) := by
    rw [one_div,← Real.rpow_neg hN0.le,← Real.rpow_natCast,← Real.rpow_mul hN0.le]
  have hPin : S*p*Real.exp ((j*k:ℕ)*E) ≤ R*N^4 := by
    have hb := mul_le_mul hS1 hp1 hp (sq_nonneg N)
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hE (Nat.cast_nonneg (j*k)))
    refine (mul_le_mul hb he (Real.exp_nonneg _) (by positivity)).trans_eq ?_
    unfold R
    ring
  change S*p*Real.exp ((j*k:ℕ)*E)*(1/N^b)^j≤_
  rw [hEA]
  calc
    _ ≤ (R*N^4)*N^(-b*j) := mul_le_mul_of_nonneg_right hPin (Real.rpow_nonneg hN0.le _)
    _ = R*N^(4-b*j) := by
      rw [show (R*N^4)*N^(-b*j)= R*(N^4*N^(-b*j)) by ring]
      rw [←Real.rpow_natCast,← Real.rpow_add hN0]
      congr 2
      push_cast
      ring
    _ ≤ R*N^(-q-1) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [hJ])) hR
    _ ≤ ((1/2)*N)*N^(-q-1) := mul_le_mul_of_nonneg_right (by linarith only [hNR])
      (Real.rpow_nonneg hN0.le _)
    _ = (1/2)*N^(-q) := by
      rw [mul_assoc]
      nth_rw 1 [←Real.rpow_one N]
      rw [←Real.rpow_add hN0,show (1:ℝ)+(-q-1)=-q by ring]

end JSP960.BookPrivateCavity

