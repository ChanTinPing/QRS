module

public import TrueFourCycleRestoreActualExcessInputs
public import TrueFourCycleSharpPaddedRate
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.WitnessMass
open scoped Topology
noncomputable section

/-- The cheap induced-rim sparsity coefficient 4 gives C=23, still
    comfortably below a .03 polynomial payment at the actual thin cut. -/
theorem restore_first_excess_stamp_numeric (n p D η : ℝ)
    (hn : 1≤n) (hp : 0≤p) (hD : 2≤D) (hUp : D≤4*n^(2*sharedCutEta))
    (hPad : n*p^2≤(11/10:ℝ)*D) (hη : 0≤η) (hη1 : η≤1/10)
    (J : ℕ) (hJ : J≤5) (m : ℕ) :
    let α := ((2*23*J:ℕ):ℝ)*((1+η)^2*timeBudget D)
    let N := (27^3:ℝ)*n*J
    let K := (11/10:ℝ)*3^(4*23)*4^(markedTimeExponent 23 5+1)
    n*p^(m+3)*((1+2*D)^(4*23)*Real.exp (Real.exp 1*(N*p^2*α))) ≤
      K*n^(2*sharedCutEta*(markedTimeExponent 23 5+1))*p^(m+1) := by
  intro α N K
  have hn0 : 0<n := by linarith
  have hD0 : 0<D := by linarith
  have hE (u : ℕ) : 0≤markedTimeExponent 23 u := by unfold markedTimeExponent; positivity
  have hEC : markedTimeExponent 23 J≤markedTimeExponent 23 5 := by
    unfold markedTimeExponent
    have hC : (J:ℝ)≤5 := by exact_mod_cast hJ
    have hP := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) J) hC 2
    norm_num at hP ⊢
    linarith only [hP]
  let M := markedTimeExponent 23 5+1
  have hM : 0≤M := by unfold M; linarith [hE 5]
  have hRate := stamped_near_padded_rate hPad hD hη hη1 23 J
  have hPR : n*p^(m+3) ≤ ((11/10:ℝ)*D)*p^(m+1) := by
    rw [show m+3=m+1+2 by omega,pow_add,show n*(p^(m+1)*p^2)=(n*p^2)*p^(m+1) by ring]
    exact mul_le_mul_of_nonneg_right hPad (pow_nonneg hp _)
  have hPow : D^markedTimeExponent 23 J≤D^markedTimeExponent 23 5 :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hEC
  calc
    _ ≤ (((11/10:ℝ)*D)*p^(m+1))*((3:ℝ)^(4*23)*D^(markedTimeExponent 23 J)) :=
      mul_le_mul hPR hRate (by positivity) (by positivity)
    _ ≤ (((11/10:ℝ)*D)*p^(m+1))*((3:ℝ)^(4*23)*D^(markedTimeExponent 23 5)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPow (by positivity)) (by positivity)
    _ = ((11/10:ℝ)*(3:ℝ)^(4*23))*D^M*p^(m+1) := by
      have he : D*D^(markedTimeExponent 23 5)=D^M := by
        calc
          _ = D^(1:ℝ)*D^(markedTimeExponent 23 5) := by rw [Real.rpow_one]
          _ = _ := by
            rw [←Real.rpow_add hD0]
            congr 1
            unfold M
            ring
      rw [show (((11/10:ℝ)*D)*p^(m+1))*((3:ℝ)^(4*23)*D^(markedTimeExponent 23 5)) =
        ((11/10:ℝ)*(3:ℝ)^(4*23))*(D*D^(markedTimeExponent 23 5))*p^(m+1) by ring,he]
    _ ≤ ((11/10:ℝ)*(3:ℝ)^(4*23))*(4*n^(2*sharedCutEta))^M*p^(m+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hD0.le hUp hM) (by positivity)) (pow_nonneg hp _)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤4) (Real.rpow_nonneg hn0.le _),
        ←Real.rpow_mul hn0.le]
      dsimp only [K,M]
      ring

theorem restore_first_excess_exponent_small :
    2*sharedCutEta*(markedTimeExponent 23 5+1)<(3/100:ℝ) := by
  norm_num [sharedCutEta,markedTimeExponent]

end
end JSP960.TrueFourCycle
