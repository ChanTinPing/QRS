module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostTemporalDeepSum
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset
open scoped BigOperators
noncomputable section

/-- The k shared clocks are paid once, while only the two arm orders
interleave. Retained-anchor arms have no two-child choice multiplier. -/
theorem off_fresh_signed_clock_split (h t : ℝ) (hh : 0<h) (ht : 0≤t) (m k : ℕ) :
    (∑ l∈range (m+1),(-1:ℝ)^m*h^(k+m)*degreeGateForkMass h l (m-l) k t)=
      ((-2*h*degreeGatePriorityPrimitive h t)^m*
        (h*degreeGatePriorityPrimitive h t)^k)/(Nat.factorial (k+m):ℝ) := by
  have hCell (l : ℕ) (hl : l∈range (m+1)) :
      (-1:ℝ)^m*h^(k+m)*degreeGateForkMass h l (m-l) k t =
        (m.choose l:ℝ)*((-1:ℝ)^m*(h*degreeGatePriorityPrimitive h t)^(k+m)/
          (Nat.factorial (k+m):ℝ)) := by
    have hLm : l+(m-l)=m := Nat.add_sub_of_le (by have H := mem_range.mp hl; omega)
    rw [degree_gate_shared_trunk_fork_mass h hh l (m-l) k t ht,hLm,
      degree_gate_chain_mass_closed h hh (k+m) t ht,mul_pow]
    ring
  rw [sum_congr rfl hCell,←sum_mul,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,
    Nat.cast_ofNat,pow_add]
  have H : (-2:ℝ)^m=2^m*(-1)^m := by rw [←mul_pow]; norm_num
  rw [show (-2*h*degreeGatePriorityPrimitive h t)=(-2)*(h*degreeGatePriorityPrimitive h t) by ring,
    mul_pow (-2 : ℝ),H]
  ring

/-- Analytic truncation error for the signed arm series, uniformly on a
nonnegative bounded clock horizon. This is separate from the genuine
deep-path geometric truncation in HostTemporalDeepSum. -/
theorem off_fresh_signed_exp_cut_error (x : ℝ) (hx : 0≤x) (J : ℕ) :
    |Real.exp (-x)-(∑ m∈range J,(-x)^m/(Nat.factorial m:ℝ))|≤
      (1/2:ℝ)^J*Real.exp (2*x) := by
  let f := fun m : ℕ=> (-x)^m/(Nat.factorial m:ℝ)
  let g := fun m : ℕ=> x^m/(Nat.factorial m:ℝ)
  let b := fun m : ℕ=> (2*x)^m/(Nat.factorial m:ℝ)
  have fS : HasSum f (Real.exp (-x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ _
  have gS : HasSum g (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ _
  have bS : HasSum b (Real.exp (2*x)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ _
  have hNorm (m : ℕ) : ‖f (m+J)‖=g (m+J) := by
    dsimp [f,g]
    rw [abs_div,abs_pow,abs_neg,abs_of_nonneg hx,
      abs_of_nonneg (by positivity : (0:ℝ)≤Nat.factorial (m+J))]
  have hF : Summable (fun m : ℕ=>‖f (m+J)‖) := by
    simpa only [hNorm] using (summable_nat_add_iff J).2 gS.summable
  have hShift : Real.exp (-x)-(∑ m∈range J,f m) = ∑' m : ℕ,f (m+J) := by
    rw [←fS.tsum_eq,←fS.summable.sum_add_tsum_nat_add J]
    ring
  have hPt (m : ℕ) : g (m+J)≤(1/2:ℝ)^J*b (m+J) := by
    have E : g (m+J)=(1/2:ℝ)^(m+J)*b (m+J) := by
      dsimp [g,b]
      rw [mul_pow,←mul_div_assoc,←mul_assoc,←mul_pow]
      norm_num
    rw [E]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num)
      (by norm_num) (by omega)) (by dsimp [b]; positivity)
  change |Real.exp (-x)-(∑ m∈range J,f m)|≤_
  rw [hShift,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hF).trans ?_
  simp_rw [hNorm]
  calc
    _ ≤ ∑' m : ℕ,(1/2:ℝ)^J*b (m+J) :=
      Summable.tsum_le_tsum hPt ((summable_nat_add_iff J).2 gS.summable)
        (((summable_nat_add_iff J).2 bS.summable).mul_left _)
    _ = (1/2:ℝ)^J*(∑' m : ℕ,b (m+J)) := by rw [tsum_mul_left]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [←bS.tsum_eq,←bS.summable.sum_add_tsum_nat_add J]
      exact le_add_of_nonneg_left (sum_nonneg (fun m _=>by dsimp [b]; positivity))

#print axioms off_fresh_signed_clock_split
#print axioms off_fresh_signed_exp_cut_error
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
