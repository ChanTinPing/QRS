module

public import TrueFourCycleEffectiveProxyForecastNativeRows
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Set Finset Filter
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology
noncomputable section

/-- A normalized center discrepancy of size κ costs at most 336κ in
natural C4 units. A small fixed κ may subsequently be chosen via the
strict little-o center tail. No unproved power decay at n^-2/3 is used. -/
theorem effective_proxy_forecast_native_budget {n : ℕ} (hn : 2≤n)
    (g : Graph) (base : Offer) (q κ : ℝ)
    (hκ : 0≤κ) (hκ₁ : κ≤1) :
    let N := (n:ℝ)
    let A := nativePrefixGradientField n g base
    let p := effectiveProxyNominalCenter n
    N^(2/3:ℝ)*|q-p|≤κ →
    (∀ i j,A i j∈Set.Icc (0:ℝ) 1) → (∀ i,(∑ j,A i j)≤6*√N) →
    (∑ i,(∑ j,signedCenter A q i j)^2)≤5*N^(8/5:ℝ) →
    |signedC4 (signedCenter A q)-signedC4 (signedCenter A p)|≤(336*κ)*N^(3/2:ℝ) := by
  classical
  intro N A p hΔ hA hR hE
  let d := |q-p|
  have hN : 1≤N := by unfold N; exact_mod_cast (show 1≤n by omega)
  have hN₀ : 0<N := zero_lt_one.trans_le hN
  have hD : d≤κ*N^(-2/3:ℝ) := by
    have H : d ≤ κ / N^(2/3:ℝ) := (le_div_iff₀ (Real.rpow_pos_of_pos hN₀ (2/3))).2
      (by simpa only [mul_comm] using hΔ)
    rw [show (-2/3:ℝ)=-(2/3) by ring,Real.rpow_neg hN₀.le,←div_eq_mul_inv]
    exact H
  have hP : |p|≤N^(-1/2:ℝ) := by
    have H : 0≤p := by unfold p effectiveProxyNominalCenter nativeDegreeScale; positivity
    rw [abs_of_nonneg H]
    calc
      _ ≤ √N/N := div_le_div_of_nonneg_right
        (Real.sqrt_le_sqrt (by change N/2≤N; linarith)) hN₀.le
      _ = _ := by rw [Real.sqrt_div_self,
        show (-1/2:ℝ)=-(1/2) by ring,Real.rpow_neg hN₀.le,←Real.sqrt_eq_rpow]
  have hd' : d≤N^(-1/2:ℝ) := by
    refine hD.trans ?_
    have h := mul_le_of_le_one_left (show 0≤N^(-2/3:ℝ) by positivity) hκ₁
    exact h.trans (Real.rpow_le_rpow_of_exponent_le hN (by norm_num))
  have hCur (z : ℝ) (hz : z∈Icc (min p q) (max p q)) : |z|≤2/√N := by
    have hAbs : |z-p|≤d := by
      unfold d
      rcases le_total p q with H|H
      · rw [min_eq_left H,max_eq_right H] at hz
        rw [abs_of_nonneg (sub_nonneg.mpr hz.1),abs_of_nonneg (sub_nonneg.mpr H)]
        linarith only [hz.2]
      · rw [min_eq_right H,max_eq_left H] at hz
        rw [abs_of_nonpos (sub_nonpos.mpr hz.2),abs_of_nonpos (sub_nonpos.mpr H)]
        linarith only [hz.1]
    have H := abs_add_le (z-p) p
    rw [sub_add_cancel] at H
    have hPwr : N^(-1/2:ℝ)=(√N)⁻¹ := by
      rw [show (-1/2:ℝ)=-(1/2) by ring,Real.rpow_neg hN₀.le,←Real.sqrt_eq_rpow]
    rw [div_eq_mul_inv,←hPwr]
    linarith only [H,hAbs,hd',hP]
  have hzB (u : Fin n) : A u u=0 := by simp [A,nativePrefixGradientField]
  have hs (u w : Fin n) : A u w=A w u := by
    have hEdge : canonicalEdge u.val w.val=canonicalEdge w.val u.val := by
      simp [canonicalEdge,min_comm,max_comm]
    by_cases huv : u=w
    · simp [huv]
    unfold A nativePrefixGradientField
    rw [if_neg huv,if_neg (Ne.symm huv),hEdge]
  have hEntry (z : ℝ) (hz : z∈Icc (min p q) (max p q)) (u w : Fin n) :
      |signedCenter A z u w|≤3 := by
    have hZ : |z|≤2 := (hCur z hz).trans
      (div_le_self (by norm_num) (Real.one_le_sqrt.mpr hN))
    by_cases h : u=w
    · simp [signedCenter,h,hzB]
    simp only [signedCenter,h,if_false,sub_zero]
    have H := abs_sub_le (A u w) 0 z
    simp only [sub_zero,zero_sub,abs_neg,abs_of_nonneg (hA u w).1] at H
    exact H.trans (by linarith only [(hA u w).2,hZ])
  have hRow (z : ℝ) (hz : z∈Icc (min p q) (max p q)) (u : Fin n) :
      (∑ w,|signedCenter A z u w|)≤8*√N := by
    have hCap (w : Fin n) : |signedCenter A z u w|≤A u w+|z| := by
      by_cases hw : u=w
      · subst w
        simp [signedCenter,hzB,abs_nonneg]
      · simp only [signedCenter,hw,if_false,sub_zero]
        simpa only [sub_zero,zero_sub,abs_neg,abs_of_nonneg (hA u w).1]
          using abs_sub_le (A u w) 0 z
    calc
      _ ≤ ∑ w,(A u w+|z|) := sum_le_sum fun w _=>hCap w
      _ = (∑ w,A u w)+N*|z| := by simp [N,sum_add_distrib,nsmul_eq_mul]
      _ ≤ 6*√N+N*(2/√N) := add_le_add (hR u)
        (mul_le_mul_of_nonneg_left (hCur z hz) hN₀.le)
      _ = _ := by
        have hh : √N≠0 := (Real.sqrt_pos.mpr hN₀).ne'
        have hNq : N*(2/√N)=2*√N := by
          field_simp [hh]
          rw [mul_assoc,Real.mul_self_sqrt hN₀.le,mul_comm]
        rw [hNq]
        ring
  let S := ∑ a,(∑ b,signedCenter A q a b)^2
  have hS : 0≤S := sum_nonneg fun _ _=>sq_nonneg _
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  have H := effective_proxy_forecast_center_polynomial A p q 3 (8*√N)
    (by norm_num) (by positivity) hs hzB hEntry hRow
  simp only [Fintype.card_fin] at H
  change _≤(8*√N)*S*d+(8*√N)*N^3*d^3+(3*3*N*(8*√N)^2/2)*d at H
  have hT₁ : (8*√N)*S*d≤(40*κ)*N^(3/2:ℝ) := by
    rw [mul_assoc (8*√N) S d]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul hE hD (abs_nonneg _) (by positivity))
      (by positivity)).trans ?_
    rw [Real.sqrt_eq_rpow]
    calc
      _ = (40*κ)*(N^(1/2:ℝ)*N^(8/5:ℝ)*N^(-2/3:ℝ)) := by ring
      _ ≤ _ := by
        rw [←Real.rpow_add hN₀,←Real.rpow_add hN₀]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hN (by norm_num)) (by positivity)
  have hT₂ : (8*√N)*N^3*d^3≤(8*κ)*N^(3/2:ℝ) := by
    have hD₃ := pow_le_pow_left₀ (abs_nonneg _) hD 3
    have hκ₃ : κ^3≤κ := by
      nlinarith only [mul_le_mul_of_nonneg_left hκ₁ (sq_nonneg κ),
        mul_le_mul_of_nonneg_left hκ₁ hκ]
    refine (mul_le_mul_of_nonneg_left hD₃ (by positivity)).trans ?_
    have hh : (N^(-2/3:ℝ))^3 = N^(-2:ℝ) := by
      rw [←Real.rpow_natCast,←Real.rpow_mul hN₀.le]
      norm_num
    rw [mul_pow,hh,Real.sqrt_eq_rpow]
    calc
      _ = (8*κ^3)*(N^(1/2:ℝ)*N^(3:ℝ)*N^(-2:ℝ)) := by rw [show N^(3:ℝ)=N^3 by simpa using Real.rpow_natCast N 3];ring
      _ = (8*κ^3)*N^(3/2:ℝ) := by rw [←Real.rpow_add hN₀,←Real.rpow_add hN₀];norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hκ₃]) (by positivity)
  have hT₃ : (3*3*N*(8*√N)^2/2)*d≤(288*κ)*N^(3/2:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hD (by positivity)).trans ?_
    calc
      _ = (288*κ)*(N^(2:ℝ)*N^(-2/3:ℝ)) := by
        rw [mul_pow,Real.sq_sqrt hN₀.le,Real.rpow_two]
        ring
      _ ≤ _ := by
        rw [←Real.rpow_add hN₀]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hN (by norm_num)) (by positivity)
  linarith only [H,hT₁,hT₂,hT₃]

end
end JSP960.TrueFourCycle
