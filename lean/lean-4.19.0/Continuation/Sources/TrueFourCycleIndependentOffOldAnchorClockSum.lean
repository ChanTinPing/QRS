module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostTemporalDeepSum
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set
open scoped Classical BigOperators
noncomputable section

/-- Two choices per trunk call, one choice per call on each retained-anchor
arm. Summing the interleavings exactly does not reintroduce a choice of child. -/
theorem off_old_anchor_length_clock_exact (h : ℝ) (hh : 0<h) (m : ℕ) :
    (∑ k∈range (m+1),∑ l∈range (m-k+1),(2:ℝ)^k*h^m*
      degreeGateForkMass h l (m-k-l) k 1) =
    ((m:ℝ)+1)*((2*degreeGateNormHorizon h)^m/(Nat.factorial m:ℝ)) := by
  let S := degreeGateNormHorizon h
  have hInner (k : ℕ) (hk : k∈range (m+1)) :
      (∑ l∈range (m-k+1),(2:ℝ)^k*h^m*degreeGateForkMass h l (m-k-l) k 1) =
      (2*S)^m/(Nat.factorial m:ℝ) := by
    have hk' : k≤m := by have H := mem_range.mp hk; omega
    calc
      _ = ∑ l∈range (m-k+1),((m-k).choose l:ℝ)*
          ((2:ℝ)^k*(S^m/(Nat.factorial m:ℝ))) := by
        apply sum_congr rfl
        intro l hl
        have hl' : l≤m-k := by have H := mem_range.mp hl; omega
        rw [degree_gate_shared_trunk_fork_mass h hh l (m-k-l) k 1 (by norm_num)]
        rw [show l+(m-k-l)=m-k by omega,show k+(m-k)=m by omega]
        rw [show (2:ℝ)^k*h^m*(((m-k).choose l:ℝ)*degreeGateChainMass h m 1)=
          ((m-k).choose l:ℝ)*(2:ℝ)^k*(h^m*degreeGateChainMass h m 1) by ring,
          degree_gate_chain_normalized_one h hh m, mul_assoc]
      _ = _ := by
        rw [←sum_mul,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
        rw [mul_pow,show (2:ℝ)^m=(2:ℝ)^(m-k)*(2:ℝ)^k by
          rw [←pow_add,show m-k+k=m by omega]]
        ring
  rw [sum_congr rfl hInner]
  simp [S,add_comm]

private theorem factorial_weighted_prefix (d : ℕ) (x : ℝ) (hx : 0≤x) :
    ∑ m∈range (d+1),((m:ℝ)+1)*(x^m/(Nat.factorial m:ℝ)) ≤
      (1+x)*Real.exp x := by
  have hFac : ∀ m : ℕ, (m:ℝ)*(x^m/(Nat.factorial m:ℝ)) =
      if m=0 then 0 else x*(x^(m-1)/(Nat.factorial (m-1):ℝ)) := by
    intro m
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one,Nat.factorial_succ,
        Nat.cast_mul,pow_succ]
      have hm : ((m+1:ℕ):ℝ)≠0 := by positivity
      have hf : (Nat.factorial m:ℝ)≠0 := by positivity
      field_simp [hm,hf]
      ring
  have hs : (∑ m∈range (d+1),(m:ℝ)*(x^m/(Nat.factorial m:ℝ))) =
      x*(∑ m∈range d,x^m/(Nat.factorial m:ℝ)) := by
    simp_rw [hFac]
    rw [sum_range_succ',mul_sum]
    simp
  calc
    _ = (∑ m∈range (d+1),x^m/(Nat.factorial m:ℝ))+
        x*(∑ m∈range d,x^m/(Nat.factorial m:ℝ)) := by
      simp_rw [add_mul,one_mul]
      rw [sum_add_distrib,hs,add_comm]
    _ ≤ Real.exp x+x*Real.exp x := add_le_add
      (Real.sum_le_exp_of_nonneg hx _) (mul_le_mul_of_nonneg_left
        (Real.sum_le_exp_of_nonneg hx _) hx)
    _ = _ := by ring

/-- Perturbed old-anchor clock envelope. The absolute O(h log h)
budget is valid even on the full finite initial range, before any sign. -/
theorem off_old_anchor_clock_envelope (h β : ℝ) (hh : 0<h) (hβ : 0≤β) (d : ℕ)
    (hSmall : degreeGateNormHorizon h*(β-1)≤1) :
    (∑ m∈range (d+1),β^m *
      (∑ k∈range (m+1),∑ l∈range (m-k+1),(2:ℝ)^k*h^m*
        degreeGateForkMass h l (m-k-l) k 1)) ≤
      (3+2*degreeGateNormHorizon h)*Real.exp 2*(1+2*h) := by
  let S := degreeGateNormHorizon h
  let x := 2*S*β
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hh).le
  have hx : 0≤x := by dsimp [x]; positivity
  have hxS : x≤2*S+2 := by
    dsimp [x,S] at *
    nlinarith only [hSmall]
  have he : Real.exp x≤Real.exp 2*(1+2*h) := by
    refine (Real.exp_le_exp.mpr hxS).trans_eq ?_
    rw [Real.exp_add]
    dsimp [S,degreeGateNormHorizon]
    rw [show 2*(Real.log (1+2*h)/2)=Real.log (1+2*h) by ring,
      Real.exp_log (by positivity)]
    ring
  calc
    _ = ∑ m∈range (d+1),((m:ℝ)+1)*(x^m/(Nat.factorial m:ℝ)) := by
      apply sum_congr rfl
      intro m _
      rw [off_old_anchor_length_clock_exact h hh m]
      dsimp [x,S]
      rw [mul_pow (2*degreeGateNormHorizon h) β]
      ring
    _ ≤ (1+x)*Real.exp x := factorial_weighted_prefix d x hx
    _ ≤ (3+2*S)*(Real.exp 2*(1+2*h)) :=
      mul_le_mul (by linarith) he (Real.exp_nonneg _) (by positivity)
    _ = _ := by ring

/-- The old-tip pin supplies one inverse h in the actual cell geometry.
The upper envelope then leaves only a logarithm, not a second local
width. hCell must be supplied by the decoded retained-anchor roster. -/
theorem off_old_anchor_paid_family_clock_sum (h β B : ℝ) (hh : 1≤h) (hβ : 0≤β)
    (hB : 0≤B) (d : ℕ) (mass : ℕ→ℕ→ℕ→ℝ)
    (hSmall : degreeGateNormHorizon h*(β-1)≤1)
    (hCell : ∀ m∈range (d+1),∀ k∈range (m+1),∀ l∈range (m-k+1),
      mass m k l≤(B/h)*(β^m*((2:ℝ)^k*h^m*
        degreeGateForkMass h l (m-k-l) k 1))) :
    (∑ m∈range (d+1),∑ k∈range (m+1),∑ l∈range (m-k+1),mass m k l) ≤
      3*B*(3+2*degreeGateNormHorizon h)*Real.exp 2 := by
  have hp : 0<h := zero_lt_one.trans_le hh
  have hC : 0≤B/h := div_nonneg hB hp.le
  let S := degreeGateNormHorizon h
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hp).le
  calc
    _ ≤ ∑ m∈range (d+1),∑ k∈range (m+1),∑ l∈range (m-k+1),
      (B/h)*(β^m*((2:ℝ)^k*h^m*degreeGateForkMass h l (m-k-l) k 1)) := by
        exact sum_le_sum (fun m hm=>sum_le_sum (fun k hk=>sum_le_sum (fun l hl=>hCell m hm k hk l hl)))
    _ = (B/h)*(∑ m∈range (d+1),β^m*
      (∑ k∈range (m+1),∑ l∈range (m-k+1),(2:ℝ)^k*h^m*degreeGateForkMass h l (m-k-l) k 1)) := by
        simp only [mul_sum,mul_assoc]
    _ ≤ (B/h)*((3+2*S)*Real.exp 2*(1+2*h)) :=
      mul_le_mul_of_nonneg_left (off_old_anchor_clock_envelope h β hp hβ d hSmall) hC
    _ ≤ (B/h)*((3+2*S)*Real.exp 2*(3*h)) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by field_simp [hp.ne']; ring

#print axioms off_old_anchor_length_clock_exact
#print axioms off_old_anchor_clock_envelope
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
