module

-- Source only. Exact open short cutoff M-1 (not the occupied cutoff).
public import TrueFourCycleAdjacentOpenNativeInteriorHead
public import TrueFourCycleAdjacentOpenSignedTailScalar
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Matrix Finset MeasureTheory
open scoped Classical BigOperators Topology
noncomputable section

/-- Separate coarse norm payment for the two signed chronological
interiors. The literal missing-pair mask may have any entries in [0,1].
This estimate pays only the signed register tail after exact reindex. -/
theorem eventually_adjacent_open_native_interior_tail_scale (B : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      let K := adjacentOpenNativeLongStart n-1
      2≤K ∧ ∀ (I : Type) [Fintype I] [DecidableEq I],
      (Fintype.card I:ℝ)≤n →
      ∀ (M : Matrix I I ℝ), (∀ i j,M i j∈Icc (0:ℝ) 1) →
      ∀ U∈Icc (0:ℝ) (Real.log (n:ℝ)),
      let A := Real.sqrt (Fintype.card I:ℝ)*‖(1 : EffectiveEucEnd I)‖^2*(32*(n:ℝ)^3)
      (2:ℝ)^2*(∑ i,∑ j,M i j)*
        (((A*(U*U)+1)+(A*U+1))*(Real.exp (4*8*U)/(2:ℝ)^(K-1))) ≤ (n:ℝ)^(-B) := by
  have hLog := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Real.tendsto_log_atTop.eventually_ge_atTop 2)
  filter_upwards [eventually_adjacent_open_shifted_log_square_tail 40 B 264 (by norm_num) 2,
    eventually_ge_atTop (1:ℕ),hLog] with n hTail hn hLog
  intro K
  let N := (n:ℝ)
  have hn₁ : 1≤N := by unfold N; exact_mod_cast hn
  have hn₀ : 0<N := zero_lt_one.trans_le hn₁
  have hM : 3≤adjacentOpenNativeLongStart n := by
    have h4 : (4:ℝ)≤(Real.log N)^2 := by
      exact (show (4:ℝ)=2^2 by norm_num).le.trans
        (pow_le_pow_left₀ (by norm_num) hLog 2)
    have hCast : (4:ℝ)≤(adjacentOpenNativeLongStart n:ℝ) := h4.trans (Nat.le_ceil _)
    have hNat : 4≤adjacentOpenNativeLongStart n := by exact_mod_cast hCast
    omega
  refine ⟨by unfold K;omega,?_⟩
  intro I hIF hID hI M hMask U hU A
  have hMass : (∑ i,∑ j,M i j)≤N^2 := by
    calc
      _ ≤ ∑ _i : I,∑ _j : I,(1:ℝ) :=
        sum_le_sum fun i _=>sum_le_sum fun j _=>(hMask i j).2
      _ = (Fintype.card I:ℝ)^2 := by
        simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,pow_two]
      _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg _) hI 2
  have hN₂ : N≤N^2 := by
    rw [pow_two]
    exact le_mul_of_one_le_right hn₀.le hn₁
  have hSqrt : Real.sqrt (Fintype.card I:ℝ)≤N :=
    (Real.sqrt_le_iff.mpr ⟨hn₀.le,hI.trans hN₂⟩)
  have hNorm : ‖(1 : EffectiveEucEnd I)‖≤1 := by
    rw [ContinuousLinearMap.one_def]
    exact ContinuousLinearMap.norm_id_le
  have hNorm₂ : ‖(1 : EffectiveEucEnd I)‖^2≤1 :=
    (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans_eq (by norm_num)
  have hA₀ : 0≤A := by unfold A; positivity
  have hA : A≤32*N^4 := by
    have hB : Real.sqrt (Fintype.card I:ℝ)*‖(1 : EffectiveEucEnd I)‖^2≤N :=
      (mul_le_mul hSqrt hNorm₂ (sq_nonneg _) hn₀.le).trans_eq (by ring)
    unfold A
    exact (mul_le_mul_of_nonneg_right hB (show 0≤32*N^3 by positivity)).trans_eq (by ring)
  have hUN : U≤N := hU.2.trans ((Real.log_le_sub_one_of_pos hn₀).trans (by linarith))
  have hUN₂ : U≤N^2 := hUN.trans hN₂
  have hU₂ : U*U≤N^2 := by
    rw [pow_two]
    exact mul_le_mul hUN hUN hU.1 hn₀.le
  have hB₀ : A*(U*U)≤32*N^6 :=
    (mul_le_mul hA hU₂ (mul_nonneg hU.1 hU.1) (by positivity)).trans_eq (by ring)
  have hB₁ : A*U≤32*N^6 :=
    (mul_le_mul hA hUN₂ hU.1 (by positivity)).trans_eq (by ring)
  have hNP : 1≤N^6 := one_le_pow₀ hn₁
  have hB : (A*(U*U)+1)+(A*U+1)≤66*N^6 := by linarith only [hB₀,hB₁,hNP]
  have hB' : (2:ℝ)^2*(∑ i,∑ j,M i j)*((A*(U*U)+1)+(A*U+1))≤264*N^8 := by
    have hu : 0 ≤ U := hU.1
    have hc := mul_le_mul hMass hB
      (show 0≤(A*(U*U)+1)+(A*U+1) by positivity) (sq_nonneg N)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hc (sq_nonneg (2:ℝ))).trans_eq (by ring)
  have hExp : Real.exp (4*8*U)≤Real.exp (32*Real.log N) :=
    Real.exp_le_exp.mpr (by linarith only [hU.2])
  have hDen : K-1=adjacentOpenNativeLongStart n-2 := by unfold K; omega
  rw [hDen,←mul_assoc]
  refine (mul_le_mul hB' (div_le_div_of_nonneg_right hExp (by positivity))
    (by positivity) (by positivity)).trans ?_
  have hEq : (264*N^8)*(Real.exp (32*Real.log N)/(2:ℝ)^(adjacentOpenNativeLongStart n-2)) =
      264*Real.exp (40*Real.log N)/(2:ℝ)^(adjacentOpenNativeLongStart n-2) := by
    have hPow : N^8=Real.exp (8*Real.log N) := by
      simpa only [Real.exp_log hn₀,Nat.cast_ofNat] using (Real.exp_natCast_mul 8 (Real.log N)).symm
    rw [hPow,←mul_div_assoc,mul_assoc,←Real.exp_add]
    rw [show 8*Real.log N+32*Real.log N=40*Real.log N by ring]
  exact hEq.le.trans hTail

#print axioms eventually_adjacent_open_native_interior_tail_scale
end
end JSP960.TrueFourCycle
