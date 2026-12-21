module

public import TrueFourCycleActualSixModerateRate
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival.Timeline Filter
open scoped Topology
noncomputable section

/-- Polynomial abstraction over the seed and the geometric clock
series. Positive v explicitly pays a free roster factor; no factor is
inserted in the marked moderate lane. -/
theorem eventually_six_analytic_exponent (K : ℝ) (hK : 0≤K)
    (v : ℝ) (q C : ℕ) {b : ℝ}
    (hb : v+(-49/100:ℝ)*q+2*sharedCutEta*markedTimeExponent C 6<b) :
    ∀ᶠ n : ℕ in atTop, ∀ p D eta : ℝ,
    0≤p → 2≤D → D≤4*(n:ℝ)^(2*sharedCutEta) →
    (n:ℝ)*p^2≤(11/10:ℝ)*D → 0≤eta → eta≤1/10 →
      K*(n:ℝ)^v*p^q*moderateSixAnalytic n p D eta C≤(n:ℝ)^b := by
  let u := markedTimeExponent C 6
  let const := K*(3:ℝ)^(4*C)*(4:ℝ)^u
  have hu : 0≤u := by unfold u markedTimeExponent; positivity
  have hA := eventual_const_rpow_absorption (c:=const) hb
  have hP := eventual_const_rpow_absorption (c:=(44/10:ℝ))
    (a:=2*sharedCutEta-1) (b:=(-98/100:ℝ)) (by norm_num [sharedCutEta])
  filter_upwards [hA,hP,eventually_ge_atTop (1:ℕ)] with n hAN hPN hn
  intro p D eta hp hD hDu hRel hEta hEtaU
  let N := (n:ℝ)
  have hN : 0<N := by change (0:ℝ)<(n:ℝ); exact_mod_cast (show 0<n by omega)
  have hD0 : 0≤D := by linarith
  have hp2 : p^2 ≤ N^(-98/100:ℝ) := by
    calc
      _ ≤ (44/10:ℝ)*N^(2*sharedCutEta-1) := by
        rw [Real.rpow_sub hN,Real.rpow_one,←mul_div_assoc]
        apply (le_div_iff₀ hN).mpr
        linarith only [hRel,hDu]
      _ ≤ _ := hPN
  have hp1 : p≤N^(-49/100:ℝ) := by
    have hpos := Real.rpow_pos_of_pos hN (-49/100:ℝ)
    rw [show (-98/100:ℝ)=(-49/100:ℝ)*(2:ℕ) by norm_num,
      Real.rpow_mul_natCast hN.le] at hp2
    by_cases ht : p≤N^(-49/100:ℝ)
    · exact ht
    · have hlt := lt_of_not_ge ht
      have hmul := mul_pos (sub_pos.mpr hlt) (show 0<p+N^(-49/100:ℝ) by linarith)
      exfalso
      nlinarith only [hmul,hp2]
  have hFirst := stamped_near_padded_rate hRel hD hEta hEtaU C 6
  change moderateSixAnalytic N p D eta C≤(3:ℝ)^(4*C)*D^u at hFirst
  have hDpow : D^u≤(4:ℝ)^u*N^(2*sharedCutEta*u) := by
    calc
      _ ≤ (4*N^(2*sharedCutEta))^u := Real.rpow_le_rpow hD0 hDu hu
      _ = (4:ℝ)^u*N^(2*sharedCutEta*u) := by
        rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_mul hN.le]
  have hPP : p^q≤N^((-49/100:ℝ)*(q:ℝ)) := by
    rw [Real.rpow_mul_natCast hN.le]
    exact pow_le_pow_left₀ hp hp1 _
  have hR := hFirst.trans (mul_le_mul_of_nonneg_left hDpow (by positivity))
  calc
    _ ≤ (K*N^v*N^((-49/100:ℝ)*(q:ℝ)))*((3:ℝ)^(4*C)*((4:ℝ)^u*N^(2*sharedCutEta*u))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hPP (mul_nonneg hK (by positivity))) hR
        (by unfold moderateSixAnalytic; positivity) (by positivity)
    _ = const*N^(v+(-49/100:ℝ)*q+2*sharedCutEta*u) := by
      rw [Real.rpow_add hN,Real.rpow_add hN]
      unfold const
      ring
    _ ≤ _ := hAN

theorem eventually_actual_six_high_scalar (K : ℝ) (hK : 0≤K) :
    ∀ᶠ n : ℕ in atTop, ∀ p D eta : ℝ,
    0≤p → 2≤D → D≤4*(n:ℝ)^(2*sharedCutEta) →
    (n:ℝ)*p^2≤(11/10:ℝ)*D → 0≤eta → eta≤1/10 →
      K*(n:ℝ)*p^45*moderateSixAnalytic n p D eta (17*40)≤(n:ℝ)^(-19:ℝ) := by
  have h := eventually_six_analytic_exponent K hK 1 45 (17*40) (b:=(-19:ℝ)) (by
    norm_num [sharedCutEta,markedTimeExponent])
  simpa only [Real.rpow_one] using h

end
end JSP960.TrueFourCycle

