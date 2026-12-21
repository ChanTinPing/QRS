module

public import SATEnergyRelay
public import Response.SATSign.TransverseGram
@[expose] public section

/-!
# Stopping weights generate the physical relay kernel

The certified matrix is not an unrelated spectral bound. At fixed
bare arm survivals A,D, its bivariate coefficients are precisely the
two independent Bernoulli stopping weights, summed over their common
trial count. The geometric sum has exactly the physical North-II
denominator 1-wV-pU-wpC. Finite blocks also have the genuine iterated
two-arm expectation. This does not assume independence of post-
selection histories; it concerns the bare arms in the local relay.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset MeasureTheory Response.ER Response.SATSign.Schur

theorem waitMass_generating (A z : ℝ) (a : ℕ) :
    (∑ i ∈ range (a+1), waitMass A i a*z^i) = A*(1-A+A*z)^a := by
  rw [add_comm (1-A),add_pow,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold waitMass binMass
  rw [mul_pow]
  ring

def bareArmKernelTerm (A D w p : ℝ) (a : ℕ) : ℝ :=
  (∑ i ∈ range (a+1), waitMass A i a*w^i) *
  (∑ j ∈ range (a+1), waitMass D j a*p^j)

theorem bareArmKernelTerm_eq (A D w p : ℝ) (a : ℕ) :
    bareArmKernelTerm A D w p a = A*D*((1-A+A*w)*(1-D+D*p))^a := by
  unfold bareArmKernelTerm
  rw [waitMass_generating,waitMass_generating,mul_pow]
  ring

theorem physical_relay_stopping_generator {A D w p : ℝ}
    (hA : A ∈ Set.Ioc 0 1) (hD : D ∈ Set.Ioc 0 1)
    (hw : w ∈ Set.Ico 0 1) (hp : p ∈ Set.Ico 0 1) :
    HasSum (bareArmKernelTerm A D w p)
      (fieldC A D/(1-w*fieldV A D-p*fieldU A D-w*p*fieldC A D)) := by
  let L := 1-A+A*w
  let R := 1-D+D*p
  have hL0 : 0 ≤ L := add_nonneg (sub_nonneg.mpr hA.2) (mul_nonneg hA.1.le hw.1)
  have hR0 : 0 ≤ R := add_nonneg (sub_nonneg.mpr hD.2) (mul_nonneg hD.1.le hp.1)
  have hL1 : L < 1 := by
    change 1-A+A*w < 1
    linarith only [mul_pos hA.1 (sub_pos.mpr hw.2)]
  have hR1 : R < 1 := by
    change 1-D+D*p < 1
    linarith only [mul_pos hD.1 (sub_pos.mpr hp.2)]
  have hprod : L*R < 1 := by
    exact (mul_le_of_le_one_right hL0 hR1.le).trans_lt hL1
  have hW : 0 < fieldW A D := by
    unfold fieldW
    linarith only [hA.1,mul_nonneg hD.1.le (sub_nonneg.mpr hA.2)]
  have hs := (hasSum_geometric_of_lt_one (mul_nonneg hL0 hR0) hprod).mul_left (A*D)
  rw [show bareArmKernelTerm A D w p = fun a => A*D*(L*R)^a from
    funext (bareArmKernelTerm_eq A D w p)]
  change HasSum (fun a : ℕ => A*D*(L*R)^a)
    (fieldC A D/(1-w*fieldV A D-p*fieldU A D-w*p*fieldC A D))
  have hid : 1-L*R = fieldW A D*(1-w*fieldV A D-p*fieldU A D-w*p*fieldC A D) :=
    fieldKernel_identity A D w p hW.ne'
  rw [← show A*D*(1-L*R)⁻¹ =
      fieldC A D/(1-w*fieldV A D-p*fieldU A D-w*p*fieldC A D) by
    rw [hid,fieldC,div_eq_mul_inv,mul_inv_rev,div_eq_mul_inv]
    ring]
  exact hs

theorem physical_two_arm_finite_coeff (ν : Law) (d i j : ℕ) :
    thinningGram ν d i j =
      ∫ a, (∫ b, ∑ k ∈ range d, waitMass a.val i k * waitMass b.val j k ∂ν.toMeasure) ∂ν.toMeasure := by
  have hin (a : UnitInterval) (k : ℕ) :
      Integrable (fun b : UnitInterval => waitMass a.val i k * waitMass b.val j k) ν.toMeasure :=
    Response.SAT.compact_int (continuous_const.mul (thinning_continuous k j))
  have hout (k : ℕ) :
      Integrable (fun a : UnitInterval => ∫ b, waitMass a.val i k * waitMass b.val j k ∂ν.toMeasure)
        ν.toMeasure := by
    simp only [integral_const_mul]
    exact Response.SAT.compact_int ((thinning_continuous k i).mul continuous_const)
  have hsum (a : UnitInterval) :
      (∫ b, ∑ k ∈ range d, waitMass a.val i k * waitMass b.val j k ∂ν.toMeasure) =
        ∑ k ∈ range d, ∫ b, waitMass a.val i k * waitMass b.val j k ∂ν.toMeasure :=
    integral_finsetSum _ (fun k _ => hin a k)
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun k _ => hout k)]
  unfold thinningGram
  apply sum_congr rfl
  intro k _
  simp only [integral_const_mul,integral_mul_const,thinning]

#print axioms waitMass_generating
#print axioms physical_relay_stopping_generator
#print axioms physical_two_arm_finite_coeff
end Response.SATModel.EnergyBridge
