module

public import TrueFourCycleNativeInitialRawRosterTail
@[expose] public section

/-! The common raw cutoff remains superpolynomial after summing
all reachable marked coordinates and n tetrahedron choices. -/
namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open Filter
open scoped Topology
noncomputable section

theorem eventually_common_raw_tape_reachable_tail (A : ℝ) :
    ∀ᶠ n : ℕ in atTop,
    (n:ℝ)*((3*(sharedUpperRows n:ℝ)+1)^(nativeTerminalDepth n)*
      (6*(6*(sharedUpperRows n:ℝ))^(nativeTerminalDepth n)/((nativeTerminalDepth n).factorial:ℝ))) ≤
        6*(n:ℝ)^(-A) := by
  have h2 := eventual_const_rpow_absorption (c:=8640) (a:=4*sharedCutEta+1/20000)
    (b:=nativeTerminalTheta) (by norm_num [sharedCutEta,nativeTerminalTheta])
  have hQ := (tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop (show 0<nativeTerminalTheta by norm_num [nativeTerminalTheta])).eventually_ge_atTop
      (20000*(|A|+1))))
  filter_upwards [h2,hQ,native_terminal_integer_bounds,eventually_ge_atTop (1:ℕ)] with
    n h2 hQ hX hn
  let N := (n:ℝ)
  let D := lowerCommonD n
  let q := nativeTerminalDepth n
  let row := sharedUpperRows n
  let B := (3*(row:ℝ)+1)*(6*(row:ℝ))
  have hN : 1≤N := by change (1:ℝ)≤(n:ℝ); exact_mod_cast hn
  have hN0 : 0<N := by linarith
  have hD : 1≤D := hX.1
  have hDhi : D≤4*N^(2*sharedCutEta) := hX.2.1
  have hR : (row:ℝ)≤3*D := hX.2.2.2.2.1
  have hRow : B≤180*D^2 := by
    have hL : 3*(row:ℝ)+1≤10*D := by linarith only [hR,hD]
    have hR' : 6*(row:ℝ)≤18*D := by linarith only [hR]
    unfold B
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
  have hTail := raw_tail_pays_effective_multiplicity (B:=B) (β:=0)
    (γ:=(1/20000:ℝ)) (P:=1) (K:=0) (A:=A) hN
    (by unfold B; positivity) hX.2.2.1 hRad (by
      have hi : (20000*(|A|+1):ℝ)≤(q:ℝ) := hQ.trans (Nat.le_ceil _)
      norm_num
      linarith only [hi,le_abs_self A])
  calc
    _ = 6*(N*(B^q/(q.factorial:ℝ))) := by
      unfold B
      rw [mul_pow (3*(row:ℝ)+1) (6*(row:ℝ))]
      dsimp only [N,row,q]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa only [Real.rpow_one,Real.rpow_zero,Nat.zero_mul,pow_zero,mul_one] using hTail) (by norm_num)

end
end JSP960.TrueFourCycle
