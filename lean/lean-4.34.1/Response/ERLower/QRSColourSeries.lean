module

public import Response.ER.Scalar
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
@[expose] public section

/-! Exact entropy series including the hard endpoint: a fully
revealed repeated colour has compatibility zero, not positive. -/
open scoped Topology
open Real Finset Filter
noncomputable section
namespace Response.ERLower.QRSColour

def entropyMass (x : ℝ) := x*log x

def entropyMonomial (j : ℕ) (z : ℝ) :=
  z^(j+2)/(((j:ℝ)+1)*((j:ℝ)+2))

theorem entropy_series {z : ℝ} (h0 : 0≤z) (h1 : z≤1) :
    HasSum (fun j => entropyMonomial j z) (entropyMass (1-z)+z) := by
  by_cases he : z=1
  · subst z
    have ha (n : ℕ) : (∑ j∈range n,entropyMonomial j 1)=1-1/((n:ℝ)+1) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ,ih,entropyMonomial,one_pow]
        push_cast
        have hp : ((n:ℝ)+1)≠0 := by positivity
        have hq : ((n:ℝ)+2)≠0 := by positivity
        field_simp
        ring
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by unfold entropyMonomial; positivity)]
    simp only [ha,sub_self,entropyMass,zero_mul,zero_add,one_div]
    have hw : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hw)
  · have hlt : |z|<1 := by rw [abs_of_nonneg h0]; exact lt_of_le_of_ne h1 he
    have hz := hasSum_pow_div_log_of_abs_lt_one hlt
    have ht : HasSum (fun n : ℕ => z^(n+2)/((n:ℝ)+2)) (-log (1-z)-z) := by
      have h := (hasSum_nat_add_iff' 1).mpr hz
      norm_num [Function.comp_def,Nat.cast_add,add_assoc] at h
      exact h
    have hh := (hz.mul_left z).sub ht
    convert hh using 1
    · funext n
      unfold entropyMonomial
      have h₁ : ((n:ℝ)+1)≠0 := by positivity
      have h₂ : ((n:ℝ)+2)≠0 := by positivity
      rw [pow_succ' z (n+1)]
      field_simp
      ring
    · unfold entropyMass
      ring

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.entropy_series
