module

public import TrueFourCycleIndependentOffFreshSignedCutAssembly
public import TrueFourCycleIndependentOffFreshNativeSectorSignedSum
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

/-- Sum the homogeneous contributions by total arm depth m, with the
original common trunk k counted once. This bridge uses the exact
native per-cell sign, without assigning any sign to residual errors. -/
theorem off_fresh_native_homogeneous_split (h : ℝ) (hh : 0<h) (m k : ℕ) :
    (∑ i∈Finset.range (m+1),
      h^(k+m) * offFreshSectorHomogeneous h (k+i) (k+(m-i)) k) =
      ((-1:ℝ)^k * degreeGateModelQ h 1) *
      (((-2*h*degreeGatePriorityPrimitive h 1)^m *
        (h*degreeGatePriorityPrimitive h 1)^k)/(Nat.factorial (k+m):ℝ)) := by
  have hEach (i : ℕ) (hi : i∈Finset.range (m+1)) :
      h^(k+m) * offFreshSectorHomogeneous h (k+i) (k+(m-i)) k =
      ((-1:ℝ)^k * degreeGateModelQ h 1) *
      ((-1:ℝ)^m*h^(k+m)*degreeGateForkMass h i (m-i) k 1) := by
    have hi' : i≤m := by have h := Finset.mem_range.mp hi; omega
    unfold offFreshSectorHomogeneous
    rw [show k+i-k=i by omega,show k+(m-i)-k=m-i by omega,
      show k+i+(m-i)=k+m by omega,pow_add]
    ring
  rw [Finset.sum_congr rfl hEach,←Finset.mul_sum,
    off_fresh_signed_clock_split h 1 hh zero_le_one m k]

/-- The last trunk clock has one rate-one entry and k−1 rate-two
entries. This algebraic identity is the sign/normalization required
to turn the native trunk series into minus the corresponding Taylor
polynomial. -/
theorem off_fresh_native_nonempty_trunk_term (u : ℝ) (j : ℕ) :
    (-1:ℝ)^(j+1)*2^j*u^j/(Nat.factorial j:ℝ) =
      -((-2*u)^j/(Nat.factorial j:ℝ)) := by
  rw [pow_succ,show -2*u=(-1)*(2*u) by ring,mul_pow,mul_pow]
  ring

theorem off_fresh_native_nonempty_trunk_taylor (S u : ℝ) (J : ℕ) :
    (∑ j∈Finset.range J,(-1:ℝ)^(j+1)*2^j*(S-u)^j/(Nat.factorial j:ℝ)) =
      -offFreshArmTaylor J (S-u) := by
  unfold offFreshArmTaylor
  rw [←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun j _ => off_fresh_native_nonempty_trunk_term (S-u) j)

#print axioms off_fresh_native_homogeneous_split
#print axioms off_fresh_native_nonempty_trunk_taylor
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
