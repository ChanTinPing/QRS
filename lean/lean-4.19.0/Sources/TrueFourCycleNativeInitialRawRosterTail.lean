module

public import TrueFourCycleNativeInitialCanonicalAnnealed
public import TrueFourCycleNativeEffectiveRawMarkedLoss
@[expose] public section

/-! The numerical tail can pay both the reachable-pivot dictionary
and the entire plausible open-link roster after true prefix spread.
There is no all-scope cardinality or raw-tail conditioning here. -/
namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open Filter
open scoped BigOperators Topology
noncomputable section

set_option maxHeartbeats 5000000 in
theorem eventually_native_effective_initial_raw_roster_tail (A : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ p : ℝ,0≤p → p≤1 → (n:ℝ)*p^2≤2*lowerCommonD n →
      let q := nativeTerminalDepth n
      let row := sharedUpperRows n
      (∑ j∈Finset.range (2*q),(n:ℝ)^j*((j:ℝ)+3)^2*p^(5+2*j))*
        (3*(row:ℝ)+1)^q*(2*(6*(row:ℝ))^q/(q.factorial:ℝ))≤(n:ℝ)^(-A) := by
  have h1 := eventual_const_rpow_absorption (c:=9) (a:=2*sharedCutEta)
    (b:=(1/1000000:ℝ)) (by norm_num [sharedCutEta])
  have h2 := eventual_const_rpow_absorption (c:=8640) (a:=4*sharedCutEta+1/20000)
    (b:=nativeTerminalTheta) (by norm_num [sharedCutEta,nativeTerminalTheta])
  have hQ := (tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop (show 0<nativeTerminalTheta by norm_num [nativeTerminalTheta])).eventually_ge_atTop
      (30000*(|A|+2))))
  have hM := eventual_const_rpow_absorption (c:=54) (a:=(3/8000:ℝ)) (b:=2) (by norm_num)
  filter_upwards [h1,h2,hQ,hM,native_terminal_integer_bounds,eventually_ge_atTop (1:ℕ)] with
    n h1 h2 hQ hM hX hn
  intro p hp hp₁ hNpq q row
  let N := (n:ℝ)
  let D := lowerCommonD n
  let B := (3*(row:ℝ)+1)*(6*(row:ℝ))
  let E := N^(1/1000000:ℝ)
  have hN : 1≤N := by change (1:ℝ)≤(n:ℝ); exact_mod_cast hn
  have hN0 : 0<N := by linarith
  have hD : 1≤D := hX.1
  have hDhi : D≤4*N^(2*sharedCutEta) := hX.2.1
  have hR : (row:ℝ)≤3*D := hX.2.2.2.2.1
  have hRow : (3*(row:ℝ)+1)*(6*(row:ℝ))≤180*D^2 := by
    have hL : 3*(row:ℝ)+1≤10*D := by linarith only [hR,hD]
    have hR' : 6*(row:ℝ)≤18*D := by linarith only [hR]
    nlinarith only [mul_le_mul hL hR' (by positivity : 0≤6*(row:ℝ)) (by positivity : 0≤10*D)]
  have hRad : 3*B*N^(1/20000:ℝ)≤(q:ℝ) := by
    have hB : 180*D^2≤2880*N^(4*sharedCutEta) := by
      have hP := pow_le_pow_left₀ (show 0≤D by linarith) hDhi 2
      rw [mul_pow,←Real.rpow_mul_natCast hN0.le] at hP
      rw [show (2*sharedCutEta)*(2:ℕ)=4*sharedCutEta by push_cast; ring] at hP
      linarith only [hP]
    calc
      _ ≤ (3*(2880*N^(4*sharedCutEta)))*N^(1/20000:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hRow.trans hB) (by norm_num)) (by positivity)
      _ = 8640*N^(4*sharedCutEta+1/20000) := by rw [Real.rpow_add hN0]; ring
      _ ≤ N^nativeTerminalTheta := h2
      _ ≤ (q:ℝ) := Nat.le_ceil _
  have hE : 1≤E := Real.one_le_rpow hN (by norm_num)
  have hD' : 2*D≤E := by
    have hBase := Real.one_le_rpow hN (show 0≤2*sharedCutEta by
      have := sharedCutEta_lower_admissible.1; positivity)
    exact (show 2*D≤9*N^(2*sharedCutEta) by linarith only [hDhi,hBase]).trans h1
  have hP (j : ℕ) (hj : j∈Finset.range (2*q)) :
      N^j*((j:ℝ)+3)^2*p^(5+2*j)≤((2*(q:ℝ))+3)^2*E^(2*q) := by
    have hj' := Finset.mem_range.mp hj
    have hJ : (j:ℝ)+3≤2*(q:ℝ)+3 := by
      have hJ : (j:ℝ)≤((2*q:ℕ):ℝ) := by exact_mod_cast hj'.le
      push_cast at hJ
      linarith only [hJ]
    rw [pow_add p 5,pow_mul p 2]
    calc
      _ = ((j:ℝ)+3)^2*(p^5*(N*p^2)^j) := by rw [mul_pow]; ring
      _ ≤ ((2*(q:ℝ))+3)^2*(1*E^(2*q)) := by
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hJ _)
          (mul_le_mul (pow_le_one₀ hp hp₁)
            ((pow_le_pow_left₀ (by positivity) (hNpq.trans hD') _).trans
              (pow_le_pow_right₀ hE hj'.le)) (by positivity) zero_le_one)
          (by positivity) (by positivity)
      _ = _ := by rw [one_mul]
  have hCount : ((2*(q:ℝ)+3)^2*E^(2*q))*(2*(q:ℝ))≤(N^2/2)*E^(2*q) := by
    have hq : 2*(q:ℝ)+1≤N^(1/8000:ℝ) := hX.2.2.2.2.2.2.2.2.1
    have hOne : 1≤N^(1/8000:ℝ) := Real.one_le_rpow hN (by norm_num)
    have hq' : 2*(q:ℝ)+3≤3*N^(1/8000:ℝ) := by linarith only [hq,hOne]
    have hPow : 2*(2*(q:ℝ)+3)^3≤N^2 := by
      calc
        _ ≤ 2*(3*N^(1/8000:ℝ))^3 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hq' 3) (by norm_num)
        _ = 54*N^(3/8000:ℝ) := by
          rw [mul_pow,←Real.rpow_mul_natCast hN0.le,show (1/8000:ℝ)*(3:ℕ)=3/8000 by norm_num]
          ring
        _ ≤ _ := hM.trans_eq (Real.rpow_natCast N 2)
    have hC : (2*(q:ℝ)+3)^2*(2*(q:ℝ))≤N^2/2 := by
      have hAux := mul_le_mul_of_nonneg_left
        (show (2*(q:ℝ))≤2*(q:ℝ)+3 by linarith) (sq_nonneg (2*(q:ℝ)+3))
      nlinarith only [hPow,hAux]
    convert mul_le_mul_of_nonneg_right hC (show 0≤E^(2*q) by positivity) using 1
    ring
  have hSum : (∑ j∈Finset.range (2*q),N^j*((j:ℝ)+3)^2*p^(5+2*j))≤(N^2/2)*E^(2*q) := by
    refine (Finset.sum_le_sum hP).trans ?_
    simpa [nsmul_eq_mul,mul_comm,mul_left_comm] using hCount
  have hTail := raw_tail_pays_effective_multiplicity (B:=B) (β:=(1/1000000:ℝ))
    (γ:=(1/20000:ℝ)) (P:=2) (K:=2) (A:=A) hN
    (by unfold B; positivity) hX.2.2.1 hRad (by
      have hi : (30000*(|A|+2):ℝ)≤(q:ℝ) := hQ.trans (Nat.le_ceil _)
      norm_num
      linarith only [hi,le_abs_self A,abs_nonneg A])
  calc
    _ ≤ ((N^2/2)*E^(2*q))*(3*(row:ℝ)+1)^q*(2*(6*(row:ℝ))^q/(q.factorial:ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hSum (by positivity)) (by positivity)
    _ = N^(2:ℝ)*E^(2*q)*(B^q/(q.factorial:ℝ)) := by
      rw [Real.rpow_two]
      unfold B
      rw [mul_pow (3*(row:ℝ)+1) (6*(row:ℝ))]
      ring
    _ ≤ _ := hTail

end
end JSP960.TrueFourCycle
