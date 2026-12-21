module

-- Source only. The adjacent power ledger does not contain proxy/private L1.
public import TrueFourCycleAdjacentOpenActualPowerRates
public import TrueFourCycleAdjacentOpenLocalBoxNumbers
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Filter JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

/-- Apart from the separately paid true→trimmed error, four quantitative
bills suffice: raw→safe, positive trim transport, a local box and the
same-forecast private Gram. No global effective source enters here. -/
theorem eventually_adjacent_open_local_box_four_bills {rho : ℝ} (hρ : 0<rho) :
    ∀ᶠ n : ℕ in atTop,∀ (P C G z : ℝ),
      let N := (n:ℝ)
      let D := lowerCommonD n
      let eta := sharedCutEta
      let eps := 61481*(N^(-eta/2)/Real.sqrt D)
      let sigma := min (eta/8) (rho/4)
      0≤P ∧ P≤N^sigma → 0≤C → 0≤G ∧ G≤N^(-rho) →
      z≤C*N^(349/250:ℝ)+P*N^(3/2:ℝ)*Real.sqrt D*(D⁻¹+eps)+
        (14*D^(-(1/4):ℝ))*(P*N^(3/2:ℝ))+G*(P*N^(3/2:ℝ)) →
      z≤(C+61497)*N^((3/2:ℝ)-sigma) := by
  have hη : 0<sharedCutEta := sharedCutEta_lower_admissible.1
  filter_upwards [eventually_adjacent_open_actual_cut_scale] with n hCut
  intro P C G z N D eta eps sigma hP hC hG hz
  rcases hCut with ⟨hN,_,hD,_,hDL,_,hInv⟩
  have hN₀ : 0<N := zero_lt_one.trans_le hN
  have hη' : 0<eta := hη
  have hση : sigma≤eta/8 := min_le_left _ _
  have hσρ : sigma≤rho/4 := min_le_right _ _
  have hA (k : ℝ) : 0≤N^k := Real.rpow_nonneg hN₀.le k
  have hQ : 0<Real.sqrt D := Real.sqrt_pos.mpr hD
  have hE : Real.sqrt D*(D⁻¹+eps)≤61482*N^(-eta/2) := by
    have hI : Real.sqrt D*D⁻¹≤N^(-eta) := by
      refine (mul_le_mul_of_nonneg_left hInv hQ.le).trans_eq ?_
      field_simp [hQ.ne']; ring
    have hT : Real.sqrt D*eps=61481*N^(-eta/2) := by
      unfold eps
      field_simp [hQ.ne']
    rw [mul_add,hT]
    have h := Real.rpow_le_rpow_of_exponent_le hN (show -eta≤-eta/2 by linarith only [hη'])
    linarith only [hI,h]
  have hScale : P*N^(3/2:ℝ)≤N^((3/2:ℝ)+sigma) := by
    refine (mul_le_mul_of_nonneg_right hP.2 (hA _)).trans_eq ?_
    rw [←Real.rpow_add hN₀,add_comm]
  have hCommon : N^((3/2:ℝ)+sigma)*N^(-eta/2)≤N^((3/2:ℝ)-sigma) := by
    rw [←Real.rpow_add hN₀]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hση,hη'])
  have hTrim : P*N^(3/2:ℝ)*Real.sqrt D*(D⁻¹+eps)≤61482*N^((3/2:ℝ)-sigma) := by
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hE (mul_nonneg hP.1 (hA _))).trans ?_
    calc
      _ = 61482*((P*N^(3/2:ℝ))*N^(-eta/2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hScale (hA _)).trans hCommon) (by norm_num)
  have hBox : (14*D^(-(1/4):ℝ))*(P*N^(3/2:ℝ))≤14*N^((3/2:ℝ)-sigma) := by
    have hR := adjacent_open_local_box_power (delta:=sigma) (N:=N) hN hD hη' (by linarith only [hση,hη']) hDL
      (by norm_num : (0:ℝ)≤1) ⟨mul_nonneg hP.1 (hA _),by simpa using hScale⟩
      (le_rfl : (14*D^(-(1/4):ℝ))*(P*N^(3/2:ℝ))≤_)
    rw [mul_one] at hR
    exact hR.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hη',hση])) (by norm_num))
  have hLast : G*(P*N^(3/2:ℝ))≤N^((3/2:ℝ)-sigma) := by
    refine (mul_le_mul hG.2 hScale (mul_nonneg hP.1 (hA _)) (hA _)).trans ?_
    rw [←Real.rpow_add hN₀]
    exact Real.rpow_le_rpow_of_exponent_le hN (by linarith only [hσρ,hρ])
  have hFirst : C*N^(349/250:ℝ)≤C*N^((3/2:ℝ)-sigma) := by
    have hSmall : eta≤1/100 := by change sharedCutEta≤_; norm_num [sharedCutEta]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN
      (by linarith only [hση,hSmall])) hC
  exact hz.trans ((add_le_add (add_le_add (add_le_add hFirst hTrim) hBox) hLast).trans_eq (by ring))

#print axioms eventually_adjacent_open_local_box_four_bills
end
end JSP960.TrueFourCycle
