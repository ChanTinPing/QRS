module

public import TrueFourCycleNativeTerminalRate
@[expose] public section

/-! At the common thin integer handoff the moderate (2≤j≤40)
genuinely stamped sector costs o(n^(-3/2)) per fixed seed triangle,
even before any signed cancellation. This price ranges over all
distinct pivots at once. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookJointSurvival.Timeline Filter
open scoped Topology
noncomputable section

def moderateSixAnalytic (n p D eta : ℝ) (C : ℕ) : ℝ :=
  (1+2*D)^(4*C) *
    Real.exp (Real.exp 1*(((27^3:ℝ)*n*6)*p^2*
      (((2*C*6:ℕ):ℝ)*((1+eta)^2*timeBudget D))))

theorem eventually_actual_six_moderate_scalar (K : ℝ) (hK : 0≤K)
    (a j : ℕ) (ha : a ≤ 5) (hj : 2 ≤ j) :
    ∀ᶠ n : ℕ in atTop, ∀ p D eta : ℝ,
    0≤p → 2≤D → D≤4*(n:ℝ)^(2*sharedCutEta) →
    (n:ℝ)*p^2≤(11/10:ℝ)*D → 0≤eta → eta≤1/10 →
      K*p^(3+j)*moderateSixAnalytic n p D eta ((2*a+15)*j)≤(n:ℝ)^(-9/4:ℝ) := by
  let C := (2*a+15)*j
  let u := markedTimeExponent C 6
  let const := K*(3:ℝ)^(4*C)*(4:ℝ)^u
  have hu : 0≤u := by unfold u markedTimeExponent; positivity
  have hUL : 2*sharedCutEta*u≤(3/50:ℝ)*j := by
    have haR : (a:ℝ)≤5 := by exact_mod_cast ha
    have hjR : (0:ℝ)≤j := Nat.cast_nonneg _
    dsimp [u,C,sharedCutEta,markedTimeExponent]
    push_cast
    norm_num
    nlinarith only [mul_nonneg (sub_nonneg.mpr haR) hjR,hjR]
  have hjR : (2:ℝ)≤j := by exact_mod_cast hj
  have hA := eventual_const_rpow_absorption (c:=const)
    (a:=(-49/100:ℝ)*((3+j:ℕ):ℝ)+(3/50:ℝ)*j) (b:=(-9/4:ℝ)) (by push_cast; linarith)
  have hP := eventual_const_rpow_absorption (c:=(44/10:ℝ))
    (a:=2*sharedCutEta-1) (b:=(-98/100:ℝ)) (by norm_num [sharedCutEta])
  filter_upwards [hA,hP,eventually_ge_atTop (1:ℕ)] with n hAN hPN hn
  intro p D eta hp hD hDu hRel hEta hEtaU
  let N := (n:ℝ)
  have hN1 : 1≤N := by change (1:ℝ)≤(n:ℝ); exact_mod_cast hn
  have hN : 0<N := by linarith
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
  have hDpow : D^u≤(4:ℝ)^u*N^((3/50:ℝ)*j) := by
    calc
      _ ≤ (4*N^(2*sharedCutEta))^u := Real.rpow_le_rpow hD0 hDu hu
      _ = (4:ℝ)^u*N^(2*sharedCutEta*u) := by rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_mul hN.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 hUL) (by positivity)
  have hPP : p^(3+j)≤N^((-49/100:ℝ)*((3+j:ℕ):ℝ)) := by
    rw [Real.rpow_mul_natCast hN.le]
    exact pow_le_pow_left₀ hp hp1 _
  have hR := hFirst.trans (mul_le_mul_of_nonneg_left hDpow (by positivity))
  calc
    _ ≤ (K*N^((-49/100:ℝ)*((3+j:ℕ):ℝ)))*((3:ℝ)^(4*C)*((4:ℝ)^u*N^((3/50:ℝ)*j))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hPP hK) hR
        (by unfold moderateSixAnalytic; positivity) (by positivity)
    _ = const*N^((-49/100:ℝ)*((3+j:ℕ):ℝ)+(3/50:ℝ)*j) := by
      rw [Real.rpow_add hN]
      unfold const
      ring
    _ ≤ _ := hAN

end
end JSP960.TrueFourCycle

