module

public import TrueFourCycleLongInjectivePhaseRectangle
public import BookPrivateCavitySameMStaticTrueDegreeGateForkIntegral
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set JSP960.BookPrivateCavity
open scoped BigOperators
noncomputable section

theorem longInjective_phase_term_product (a b : ℕ) (u : ℝ) :
    longInjectivePhaseTerm a u*longInjectivePhaseTerm b u =
      ((a+b).choose a:ℝ)*longInjectivePhaseTerm (a+b) u := by
  unfold longInjectivePhaseTerm
  rw [pow_add]
  have hF (n : ℕ) : (Nat.factorial n:ℝ)≠0 := by positivity
  have hN := Nat.choose_mul_factorial_mul_factorial (show a≤a+b by omega)
  rw [show a+b-a=b by omega] at hN
  have H : ((a+b).choose a:ℝ)*(Nat.factorial a:ℝ)*(Nat.factorial b:ℝ)=
      (Nat.factorial (a+b):ℝ) := by exact_mod_cast hN
  field_simp [hF]
  linear_combination u^a*u^b*(-H)

theorem longInjective_phase_term_neg (a : ℕ) (u : ℝ) :
    longInjectivePhaseTerm a (-u)=(-1:ℝ)^a*longInjectivePhaseTerm a u := by
  unfold longInjectivePhaseTerm
  rw [show -u=(-1:ℝ)*u by ring,mul_pow,mul_div_assoc]

/-- Normalization includes one factor `(-1)` for the shared fork
birth, and (2^k) only for the pre-fork trunk. The same ordered
carrier already counts both arm orientations. -/
theorem longInjective_phase_shared_fork_atom (S : ℝ) (k a b : ℕ) :
    (-1:ℝ)^(k+1+a+b)*2^k*((a+b).choose a:ℝ)*
      longInjectivePhaseTerm (k+(a+b)+1) S =
    -(∫ u in (0:ℝ)..S,
       ((-2:ℝ)^k*longInjectivePhaseTerm k (S-u))*
       (longInjectivePhaseTerm a (-u)*longInjectivePhaseTerm b (-u))) := by
  have hPoint (u : ℝ) :
      ((-2:ℝ)^k*longInjectivePhaseTerm k (S-u))*
        (longInjectivePhaseTerm a (-u)*longInjectivePhaseTerm b (-u)) =
      ((-2:ℝ)^k*(-1:ℝ)^a*(-1:ℝ)^b*((a+b).choose a:ℝ))*
        (longInjectivePhaseTerm k (S-u)*longInjectivePhaseTerm (a+b) u) := by
    rw [longInjective_phase_term_neg a,longInjective_phase_term_neg b]
    rw [show ((-1:ℝ)^a*longInjectivePhaseTerm a u)*((-1:ℝ)^b*longInjectivePhaseTerm b u) =
      ((-1:ℝ)^a*(-1:ℝ)^b)*(longInjectivePhaseTerm a u*longInjectivePhaseTerm b u) by ring,
      longInjective_phase_term_product]
    ring
  simp_rw [hPoint,intervalIntegral.integral_const_mul,longInjective_phase_beta]
  rw [show (-2:ℝ)=(-1)*2 by norm_num,mul_pow,pow_add,pow_add,pow_add,pow_one]
  ring

end
end JSP960.TrueFourCycle
