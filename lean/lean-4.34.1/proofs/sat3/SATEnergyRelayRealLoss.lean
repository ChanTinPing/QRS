module

public import SATEnergyFullRelayResponse
@[expose] public section

/-!
# The physical off-path loss pays its column-zero deficit

At fixed bare arms, replacing C by the real soft-unset mass S does
not change the denominator. It subtracts the coefficient
(1 - S/C) times the actual stopped-arm row. The j=0 column alone
gives the lower bound (C - S) V^n used by the clock proof. A
sign-exchange law can therefore be applied to a definite positive
row, not to a heuristic derivative or a different selected branch.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.SATSign.Schur

theorem fieldC_pos_of_arms {A D : ℝ} (hA : A ∈ Set.Ioc 0 1) (hD : D ∈ Set.Ioc 0 1) :
    0 < fieldC A D := by
  unfold fieldC
  refine div_pos (mul_pos hA.1 hD.1) ?_
  unfold fieldW
  linarith only [hA.1,mul_nonneg hD.1.le (sub_nonneg.mpr hA.2)]

theorem localRelayRow_summable {A D : ℝ} (hA : A ∈ Set.Ioc 0 1) (hD : D ∈ Set.Ioc 0 1)
    (h : ℕ → ℝ) (hh : ∀ j, h j ∈ Set.Icc 0 1) (n : ℕ) :
    Summable (fun a => waitMass A n a * localArmWeight D h a) :=
  Summable.of_nonneg_of_le (fun a => mul_nonneg (waitMass_nonneg hA.1.le hA.2 _ _)
    (localArmWeight_range ⟨hD.1.le,hD.2⟩ h hh a).1)
    (fun a => mul_le_of_le_one_right (waitMass_nonneg hA.1.le hA.2 _ _)
      ((localArmWeight_range ⟨hD.1.le,hD.2⟩ h hh a).2.trans hD.2))
    (waitMass_hasSum hA.1 hA.2 n).summable

theorem localRelayRow_unit {A D : ℝ} (hA : A ∈ Set.Ioc 0 1) (hD : D ∈ Set.Ioc 0 1)
    (h : ℕ → ℝ) (hh : ∀ j, h j ∈ Set.Icc 0 1) (n : ℕ) :
    localRelayRow A D h n ∈ Set.Icc 0 1 := by
  have hs := localRelayRow_summable hA hD h hh n
  refine ⟨tsum_nonneg (fun a => mul_nonneg (waitMass_nonneg hA.1.le hA.2 _ _)
    (localArmWeight_range ⟨hD.1.le,hD.2⟩ h hh a).1),?_⟩
  exact (hs.tsum_le_tsum (fun a => mul_le_of_le_one_right (waitMass_nonneg hA.1.le hA.2 _ _)
      ((localArmWeight_range ⟨hD.1.le,hD.2⟩ h hh a).2.trans hD.2))
    (waitMass_hasSum hA.1 hA.2 n).summable).trans_eq (waitMass_hasSum hA.1 hA.2 n).tsum_eq

theorem physical_relay_baseColumn {A D : ℝ} (hA : A ∈ Set.Ioc 0 1) (hD : D ∈ Set.Ioc 0 1)
    (n : ℕ) : HasSum (fun a => waitMass A n a * waitMass D 0 a) (fieldC A D * (fieldV A D)^n) := by
  have h := physical_relay_column hD hA (show (0:ℝ) ∈ Set.Ico 0 1 from ⟨le_rfl,zero_lt_one⟩) n
  have hk (a : ℕ) : D*(1-D+D*0)^a*waitMass A n a = waitMass A n a*waitMass D 0 a := by
    unfold waitMass binMass
    simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,Nat.sub_zero,one_mul,mul_zero,add_zero]
    ring
  simp_rw [hk,zero_mul,sub_zero,add_zero,div_one] at h
  have hC : fieldC D A = fieldC A D := by unfold fieldC fieldW; congr 1 <;> ring
  have hV : fieldU D A = fieldV A D := by unfold fieldU fieldV fieldW; congr 1; ring
  simpa only [hC,hV] using h

theorem localRelayRow_ge_baseColumn {A D : ℝ}
    (hA : A ∈ Set.Ioc 0 1) (hD : D ∈ Set.Ioc 0 1)
    (h : ℕ → ℝ) (hh : ∀ j, h j ∈ Set.Icc 0 1) (h0 : h 0 = 1) (n : ℕ) :
    fieldC A D*(fieldV A D)^n ≤ localRelayRow A D h n := by
  rw [← (physical_relay_baseColumn hA hD n).tsum_eq]
  refine (physical_relay_baseColumn hA hD n).summable.tsum_le_tsum (fun a => ?_)
    (localRelayRow_summable hA hD h hh n)
  apply mul_le_mul_of_nonneg_left _ (waitMass_nonneg hA.1.le hA.2 _ _)
  have hl := Finset.single_le_sum (s := range (a+1)) (a := 0)
    (f := fun j => waitMass D j a*h j)
    (fun j _ => mul_nonneg (waitMass_nonneg hD.1.le hD.2 _ _) (hh j).1)
    (mem_range.mpr (Nat.zero_lt_succ _))
  simpa only [h0,mul_one,localArmWeight] using hl

theorem localRelayRow_real_offpath_loss {A D S : ℝ}
    (hA : A ∈ Set.Ioc 0 1) (hD : D ∈ Set.Ioc 0 1)
    (h : ℕ → ℝ) (hh : ∀ j, h j ∈ Set.Icc 0 1) (h0 : h 0 = 1)
    (hle : S ≤ fieldC A D) (n : ℕ) :
    (fieldC A D-S)*(fieldV A D)^n ≤
      (1-S/fieldC A D)*localRelayRow A D h n := by
  have hc := fieldC_pos_of_arms hA hD
  have hg : 0 ≤ 1-S/fieldC A D := sub_nonneg.mpr ((div_le_one hc).mpr hle)
  have hm := mul_le_mul_of_nonneg_left (localRelayRow_ge_baseColumn hA hD h hh h0 n) hg
  have he : (1-S/fieldC A D)*fieldC A D = fieldC A D-S := by
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hc.ne']
  rw [← mul_assoc,he] at hm
  exact hm

theorem physical_softRelay_full_response {A D w S : ℝ}
    (hA : A ∈ Set.Ioc 0 1) (hD : D ∈ Set.Ioc 0 1) (hw : w ∈ Set.Ico 0 1)
    (h : ℕ → ℝ) (hh : ∀ j, h j ∈ Set.Icc 0 1) :
    (∑' n, (S/fieldC A D)*localRelayRow A D h n*w^n) =
      S/(1-w*fieldV A D) *
        (∑' j, h j*((fieldU A D+w*fieldC A D)/(1-w*fieldV A D))^j) := by
  simp_rw [mul_assoc (S/fieldC A D)]
  rw [tsum_mul_left,physical_relay_full_response hA hD hw h hh]
  have hc : fieldC A D ≠ 0 := (fieldC_pos_of_arms hA hD).ne'
  rw [← mul_assoc,div_mul_div_comm,mul_comm (fieldC A D),mul_div_mul_right _ _ hc]

#print axioms physical_relay_baseColumn
#print axioms localRelayRow_real_offpath_loss
#print axioms physical_softRelay_full_response
end Response.SATModel.EnergyBridge
