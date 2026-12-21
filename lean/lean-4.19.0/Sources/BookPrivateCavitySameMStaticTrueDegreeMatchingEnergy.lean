module

public import BookPrivateCavitySameMStaticTrueDegreeMatchingResponse
@[expose] public section
/-! Coarse signless response energy inequality (the sharp Gaussian
constant is not needed for the static-vs-true bridge). -/
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators
noncomputable section

theorem match_energy_pointwise_cross (s c z π : ℝ)
    (hs : |s|≤2) (hc : |c-z|≤π) (_hπ : 0≤π) :
    |-2*s*c|≤4*|z|+s^2/6+6*π^2 := by
  have he : -2*s*c=(-2*s)*z+(-2*s)*(c-z) := by ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (-2*s) z,abs_mul (-2*s) (c-z),abs_mul (-2:ℝ) s]
  norm_num
  have h1 : 2*|s| *|z|≤4*|z| := by
    exact mul_le_mul_of_nonneg_right (by linarith only [hs]) (abs_nonneg _)
  have h2 : 2*|s| *|c-z|≤2*|s| *π := mul_le_mul_of_nonneg_left hc (by positivity)
  have h3 : 2*|s| *π≤s^2/6+6*π^2 := by nlinarith only [sq_nonneg (|s|-6*π),sq_abs s]
  linarith only [h1,h2,h3]

theorem match_energy_jump_square (s b c z π : ℝ)
    (hb : b = -s+c) (hz : |z|≤2) (hc : |c-z|≤π) (_hπ : 0≤π) :
    b^2≤2*s^2+8*|z|+4*π^2 := by
  have hB : b^2≤2*s^2+2*c^2 := by rw [hb]; nlinarith only [sq_nonneg (s+c)]
  have hC : c^2≤2*z^2+2*(c-z)^2 := by nlinarith only [sq_nonneg (2*z-c)]
  have hZ : z^2≤2*|z| := by
    rw [←sq_abs z,pow_two]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  have hP : (c-z)^2≤π^2 := by
    rw [←sq_abs (c-z)]
    exact pow_le_pow_left₀ (abs_nonneg _) hc _
  linarith only [hB,hC,hZ,hP]

theorem match_energy_variance_from_drift {I : Type*} [DecidableEq I]
    (E : Finset I) (rho s b c z rem : I→ℝ) (π bad D : ℝ)
    (hρ : ∀ e∈E,0≤rho e) (_hπ : 0≤π) (_hbad : 0≤bad)
    (hs : ∀ e∈E,|s e|≤2) (hz : ∀ e∈E,|z e|≤2)
    (hc : ∀ e∈E,|c e-z e|≤π) (hb : ∀ e∈E,b e= -s e+c e)
    (hRem : ∀ e∈E,0≤rem e)
    (hSign : (3/4:ℝ)*D≤(∑ e∈E,rho e*(s e)^2)+bad) :
    let Y := (∑ e∈E,rho e*(-2*s e*b e+rem e))-D
    let V := ∑ e∈E,rho e*(b e)^2
    V≤4*Y+(16/3:ℝ)*bad+24*(∑ e∈E,rho e*|z e|)+28*π^2*(∑ e∈E,rho e) := by
  intro Y V
  let A := ∑ e∈E,rho e*(s e)^2
  let R := ∑ e∈E,rho e*|z e|
  let T := ∑ e∈E,rho e
  have hY : A/2-(4/3:ℝ)*bad-4*R-6*π^2*T≤Y := by
    have hL : ∑ e∈E,rho e*((11/6:ℝ)*(s e)^2-4*|z e|-6*π^2) ≤
        ∑ e∈E,rho e*(-2*s e*b e+rem e) := by
      apply sum_le_sum
      intro e he
      apply mul_le_mul_of_nonneg_left _ (hρ e he)
      rw [hb e he]
      have hh := (abs_le.mp (match_energy_pointwise_cross (s e) (c e) (z e) π
        (hs e he) (hc e he) _hπ)).1
      nlinarith only [hh,hRem e he]
    have hS : (∑ e∈E,rho e*((11/6:ℝ)*(s e)^2-4*|z e|-6*π^2)) =
        (11/6:ℝ)*A-4*R-6*π^2*T := by
      unfold A R T
      rw [mul_sum,mul_sum,mul_sum,←sum_sub_distrib,←sum_sub_distrib]
      exact sum_congr rfl (fun _ _=>by ring)
    rw [hS] at hL
    have hSign' : (3/4:ℝ)*D≤A+bad := hSign
    dsimp only [Y]
    linarith only [hL,hSign']
  have hV : V≤2*A+8*R+4*π^2*T := by
    calc
      _ ≤ ∑ e∈E,rho e*(2*(s e)^2+8*|z e|+4*π^2) :=
        sum_le_sum (fun e he=>mul_le_mul_of_nonneg_left
          (match_energy_jump_square (s e) (b e) (c e) (z e) π (hb e he) (hz e he) (hc e he) _hπ) (hρ e he))
      _ = _ := by
        unfold A R T
        rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
        exact sum_congr rfl (fun _ _=>by ring)
  linarith only [hY,hV]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
