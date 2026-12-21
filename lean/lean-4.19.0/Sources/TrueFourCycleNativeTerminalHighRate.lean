module

public import TrueFourCycleNativeTerminalRate
@[expose] public section

/-! The numerical price for an actual high terminal pair is smaller
than n^(-19) per fixed physical pivot and pair. No approximate counts
of those pivots or pair locations are used in deriving this price. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.WitnessMass
open JSP960.BookJointSurvival.Timeline Filter
open scoped Topology
noncomputable section

def terminalHighC : ℕ := 19*40
def terminalHighE : ℕ := 2*40+terminalHighC+1
def terminalHighShapeConstant : ℝ :=
  ((40+1:ℕ):ℝ)*27^terminalHighC*43^terminalHighC*2^terminalHighE *
    (43^terminalHighE*(terminalHighE.factorial:ℝ)*Real.exp 1)

def terminalHighAnalytic (n p D eta : ℝ) : ℝ :=
  (1+2*D)^(4*terminalHighC) *
    Real.exp (Real.exp 1*(((27^3:ℝ)*n*4)*p^2*
      (((2*terminalHighC*4:ℕ):ℝ)*((1+eta)^2*timeBudget D))))

set_option exponentiation.threshold 3500 in
theorem eventually_native_terminal_high_scalar (K : ℝ) (hK : 0≤K) :
    ∀ᶠ n : ℕ in atTop, ∀ p D eta : ℝ,
    0≤p → 2≤D → D≤4*(n:ℝ)^(2*sharedCutEta) →
    (n:ℝ)*p^2≤(11/10:ℝ)*D → 0≤eta → eta≤1/10 →
      K*n*p^44*terminalHighAnalytic n p D eta≤(n:ℝ)^(-19:ℝ) := by
  let u := markedTimeExponent terminalHighC 4
  let const := K*(3:ℝ)^(4*terminalHighC)*(4:ℝ)^u
  have hu : 0≤u := by unfold u markedTimeExponent; positivity
  have hUL : 2*sharedCutEta*u≤1 := by
    norm_num [u,sharedCutEta,markedTimeExponent,terminalHighC]
  have hA := eventual_const_rpow_absorption (c:=const)
    (a:=1+(-49/100:ℝ)*44+1) (b:=(-19:ℝ)) (by norm_num)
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
  have hFirst := stamped_near_padded_rate hRel hD hEta hEtaU terminalHighC 4
  change terminalHighAnalytic N p D eta≤(3:ℝ)^(4*terminalHighC)*D^u at hFirst
  have hDpow : D^u≤(4:ℝ)^u*N := by
    calc
      _ ≤ (4*N^(2*sharedCutEta))^u := Real.rpow_le_rpow hD0 hDu hu
      _ = (4:ℝ)^u*N^(2*sharedCutEta*u) := by rw [Real.mul_rpow (by norm_num) (by positivity),←Real.rpow_mul hN.le]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow_of_exponent_le hN1 hUL).trans_eq (Real.rpow_one N)) (by positivity)
  have hPP : p^44≤N^((-49/100:ℝ)*44) := by
    rw [show ((-49/100:ℝ)*44)=(-49/100:ℝ)*(44:ℕ) by norm_num,Real.rpow_mul_natCast hN.le]
    exact pow_le_pow_left₀ hp hp1 _
  have hR := hFirst.trans (mul_le_mul_of_nonneg_left hDpow (by positivity))
  calc
    _ ≤ (K*N*(N^((-49/100:ℝ)*44)))*((3:ℝ)^(4*terminalHighC)*((4:ℝ)^u*N)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hPP (by positivity)) hR
        (by unfold terminalHighAnalytic; positivity) (by positivity)
    _ = const*N^(1+(-49/100:ℝ)*44+1) := by
      rw [Real.rpow_add hN,Real.rpow_add hN,Real.rpow_one]
      unfold const
      ring
    _ ≤ _ := hAN

end
end JSP960.TrueFourCycle

