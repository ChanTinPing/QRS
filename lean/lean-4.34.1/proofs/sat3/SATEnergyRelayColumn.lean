module

public import SATEnergyRelayGenerator
public import Mathlib.Analysis.SpecificLimits.Normed
@[expose] public section

/-!
# A single relay column is a negative-binomial stopping sum

The physical one-slot update uses (U+wC)/(1-wV). For each column
j, summing the actual stopping weights gives its exact factor at the
unperturbed off-path soft mass C. This removes any inference from an
unrelated formal generating function before inserting the real soft
mass S or an off-path loss.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.SATSign.Schur

theorem physical_relay_column {A D w : ℝ}
    (hA : A ∈ Set.Ioc 0 1) (hD : D ∈ Set.Ioc 0 1) (hw : w ∈ Set.Ico 0 1) (j : ℕ) :
    HasSum (fun a => A*(1-A+A*w)^a*waitMass D j a)
      (fieldC A D/(1-w*fieldV A D) * ((fieldU A D+w*fieldC A D)/(1-w*fieldV A D))^j) := by
  let L := 1-A+A*w
  let R := (1-D)*L
  let F : ℕ → ℝ := fun a => A*L^a*waitMass D j a
  let B := A*D*(D*L)^j
  have hL0 : 0 ≤ L := add_nonneg (sub_nonneg.mpr hA.2) (mul_nonneg hA.1.le hw.1)
  have hL1 : L < 1 := by
    change 1-A+A*w < 1
    linarith only [mul_pos hA.1 (sub_pos.mpr hw.2)]
  have hR0 : 0 ≤ R := mul_nonneg (sub_nonneg.mpr hD.2) hL0
  have hR1 : R < 1 := by
    change (1-D)*L < 1
    rw [mul_comm]
    exact (mul_le_of_le_one_right hL0 (sub_le_self _ hD.1.le)).trans_lt hL1
  have hW : 0 < fieldW A D := by
    unfold fieldW
    linarith only [hA.1,mul_nonneg hD.1.le (sub_nonneg.mpr hA.2)]
  have hRnorm : ‖R‖ < 1 := by simpa only [Real.norm_eq_abs,abs_of_nonneg hR0] using hR1
  have hf (n : ℕ) : F (n+j) = B * (((n+j).choose j:ℝ)*R^n) := by
    unfold F B R waitMass binMass
    rw [Nat.add_sub_cancel,pow_add,mul_pow,mul_pow]
    ring
  have hgeom := (hasSum_choose_mul_geometric_of_norm_lt_one j hRnorm).mul_left B
  have hsum0 : ∑ a ∈ range j,F a = 0 := by
    refine sum_eq_zero (fun a ha => ?_)
    have hm : a.choose j = 0 := Nat.choose_eq_zero_of_lt (mem_range.mp ha)
    simp only [F,waitMass,binMass,hm,Nat.cast_zero,zero_mul,mul_zero]
  have hs : HasSum F (B / (1-R)^(j+1)) := by
    apply (hasSum_nat_add_iff' j).mp
    rw [show (fun a => F (a+j)) = fun a => B*(((a+j).choose j:ℝ)*R^a)
      from funext hf]
    rw [hsum0,sub_zero]
    simpa only [mul_one_div] using hgeom
  have hWden : 1-R = fieldW A D * (1-w*fieldV A D) := by
    have hh := fieldKernel_identity A D w 0 hW.ne'
    simpa only [mul_zero,zero_mul,add_zero,sub_zero,R,L,mul_comm (1-D)] using hh
  have hU : D*L = fieldW A D*(fieldU A D+w*fieldC A D) := by
    unfold L fieldU fieldC
    field_simp [hW.ne']
  have hVne : 1-w*fieldV A D ≠ 0 := by
    intro he
    rw [he,mul_zero] at hWden
    linarith only [hR1,hWden]
  have he : D*L/(1-R) = (fieldU A D+w*fieldC A D)/(1-w*fieldV A D) := by
    rw [hWden,hU]
    field_simp [hW.ne',hVne]
  have hc : A*D/(1-R) = fieldC A D/(1-w*fieldV A D) := by
    rw [hWden,fieldC,div_div]
  have htotal : B / (1-R)^(j+1) =
      fieldC A D/(1-w*fieldV A D) * ((fieldU A D+w*fieldC A D)/(1-w*fieldV A D))^j := by
    rw [← he,← hc,div_pow,div_mul_div_comm,pow_succ]
    unfold B
    rw [mul_comm (1-R)]
  exact htotal ▸ hs

#print axioms physical_relay_column
end Response.SATModel.EnergyBridge
