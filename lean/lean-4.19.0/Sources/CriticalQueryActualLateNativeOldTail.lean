module

public import CriticalQueryActualOldReferenceTail
public import CriticalQueryActualLateNativeDepth
public import CriticalQueryActualLateSevenTermPower
@[expose] public section

/-! The old-exposure square error is paid at the correct normalization.
The auxiliary D in the symbolic triple estimate is a dimensionless
constant, not the mean degree of the host. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable JSP960.BookJointSurvival.Timeline
open scoped Topology
set_option linter.unnecessarySeqFocus false
noncomputable section

set_option maxHeartbeats 1600000 in
theorem native_old_square_power_tail
    (a : ℝ) (ha : (3/4:ℝ)≤a) (ha' : a<4/5) (m : ℕ) :
    ∃ γ δ : ℝ,0<γ ∧ 0<δ ∧
      ∀ᶠ n : ℕ in atTop,∀ z : OriginalRank n,
      ∀ W : FixedRawHostWindow (terminalSampleHost n z),
      let G := terminalSampleHost n z
      let R := Real.sqrt (n:ℝ)
      ∀ W' : ℕ, ∀ _d : Fin n, ∀ hr : W.r≤(univ : Finset (Fin n)).card,
      ∀ P : List (IntegerAction W')→FiniteLaw (IntegerAction W'),
      (W.K:ℝ)≤R^a → ((W.cap:ℝ)+2)≤R^γ → (W.B:ℝ)≤R^γ → (W.Δ:ℝ)≤2*R →
      2*(W.K*W.Δ+W.K)≤n →
      (∀ x,2*(W.K*W.B+W.K+W.cap)≤(neighbors G x).card) →
      (FixedRawHostWindow.ω G W)^m*(2*(n:ℝ))≤1 →
      let T := initCanonical (univ : Finset (Fin n)) W.r hr
      probability (pathLaw (orderedLiftKernel G T W' P) [] W.K)
        (fun w=>ordinalCountScriptGood W.cap W.K [] ((countLabelEquiv W.K).symm w).1 ∧
          R^(2-δ)<costSum (physicalOldLocalSquare G T W') (finalHistory W.K [] w))≤
        (3*(((2:ℝ)^m*4)^(10*(m+1))))*R^(-δ) := by
  let g := 4-5*a
  let γ := g/(1000*((m:ℝ)+1))
  let C' := 100*((m:ℝ)+1)*γ
  let δ := g/8
  have hg : 0<g := by unfold g; linarith
  have hγ : 0<γ := by unfold γ; positivity
  have hδ : 0<δ := by unfold δ; positivity
  have hγb : γ≤g/1000 := by
    change g/(1000*((m:ℝ)+1))≤g/1000
    apply div_le_div_of_nonneg_left hg.le (by norm_num)
    nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  have hC' : C'=g/10 := by
    unfold C' γ
    field_simp
    ring
  have hM₁ : 5*(a+γ)+2*(2*γ)-4≤ -(2*δ) := by unfold δ; unfold g at *; linarith
  have hM₂ : 3*(a+γ)+2*(2*γ)+(γ+C')-3≤ -(2*δ) := by rw [hC']; unfold δ; unfold g at *; linarith
  have hM₃ : 2*(a+γ)+2*(2*γ)+(γ+C')-2≤ -(2*δ) := by rw [hC']; unfold δ; unfold g at *; linarith
  let K₁ : ℝ := 2*4^(10*(m+1))
  let K₂ : ℝ := max ((2:ℝ)^5*5^2) ((3:ℝ)^5*5^3)
  have hT₁ := eventual_const_rpow_absorption (c:=K₁) (show (0:ℝ)<γ/2 by positivity)
  have hT₂ := eventual_const_rpow_absorption (c:=K₂) (show (0:ℝ)<γ/2 by positivity)
  refine ⟨γ,δ,hγ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),hT₁,hT₂] with n hn hT₁ hT₂
  intro z W
  dsimp only
  intro W' d hr P hKa hCa hBa hΔ hHalf hChild hMix
  let R := Real.sqrt (n:ℝ)
  let G := terminalSampleHost n z
  let B : ℝ := W.B
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := zero_lt_one.trans_le hn1
  have hR1 : 1≤R := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn1
  have hR0 : 0<R := zero_lt_one.trans_le hR1
  have hRS : R^2=(n:ℝ) := Real.sq_sqrt hn0.le
  have hPow : R^γ=(n:ℝ)^(γ/2) := by
    unfold R
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hn0.le]
    congr 1; ring
  have hK₁ : K₁≤R^γ := by rw [hPow]; simpa only [Real.rpow_zero,mul_one] using hT₁
  have hK₂ : K₂≤R^γ := by rw [hPow]; simpa only [Real.rpow_zero,mul_one] using hT₂
  have hK : (W.K:ℝ)*(W.cap+1)≤R^(a+γ) := by
    exact latePhysicalPowerMul R _ _ a γ hR0 (Nat.cast_nonneg _) (by positivity) hKa
      ((show (W.cap:ℝ)+1≤(W.cap:ℝ)+2 by linarith).trans hCa)
  have hB : B≤R^(2*γ) := hBa.trans (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith))
  have hE : actualIsolatedTripleRate (V:=Fin n) W.Δ W.B (10*(m+1))≤(1:ℝ)*R^(2*γ-1) := by
    have hh := mul_le_mul hΔ hBa (Nat.cast_nonneg _) (by positivity : 0≤2*R)
    have hc := mul_le_mul_of_nonneg_left hh (by positivity : 0≤(4:ℝ)^(10*(m+1))/(n:ℝ))
    unfold actualIsolatedTripleRate
    rw [Fintype.card_fin,one_mul]
    apply hc.trans
    have he : (4:ℝ)^(10*(m+1))/(n:ℝ)*(2*R*R^γ)=K₁*R^(γ-1) := by
      rw [←hRS,Real.rpow_sub hR0,Real.rpow_one]
      unfold K₁
      field_simp [hR0.ne']; ring
    rw [he]
    have ht := mul_le_mul_of_nonneg_right hK₁ (Real.rpow_nonneg hR0.le (γ-1))
    exact ht.trans_eq (by rw [←Real.rpow_add hR0]; congr 1; ring)
  have hPattern (j : ℕ) (hj : j=2 ∨ j=3) :
      (fivePatternFactor W.cap m j:ℝ)≤R^(γ+C') := by
    have ha : ((j:ℝ)^5)*5^j≤R^γ := by
      rcases hj with rfl|rfl
      · exact (le_max_left _ _).trans hK₂
      · exact (le_max_right _ _).trans hK₂
    have hh : ((W.cap:ℝ)+2)^(100*(m+1))≤R^C' := by
      have hu := pow_le_pow_left₀ (by positivity : (0:ℝ)≤(W.cap:ℝ)+2) hCa (100*(m+1))
      rw [←Real.rpow_mul_natCast hR0.le] at hu
      apply hu.trans_eq
      congr 1
      unfold C'
      push_cast
      ring
    have h := latePhysicalPowerMul R _ _ γ C' hR0 (by positivity)
      (show (0:ℝ)≤((W.cap:ℝ)+2)^(100*(m+1)) by positivity) ha hh
    unfold fivePatternFactor
    push_cast
    rw [←pow_mul]
    have hs : 20*(m+1)*5=100*(m+1) := by omega
    simpa only [hs] using h
  have hMix' : (FixedRawHostWindow.ω G W)^m*(2*(Fintype.card (Fin n):ℝ))≤1 := by
    simpa only [Fintype.card_fin] using hMix
  have hHalf' : 2*(W.K*W.Δ+W.K)≤Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hHalf
  have he := actual_physical_old_square_reference_tail G W W' d hr P W.K le_rfl hHalf' hChild m hMix'
    R 1 (a+γ) (2*γ) (γ+C') (2*δ) (R^(-δ)) hR1 (by norm_num)
    (Real.rpow_pos_of_pos hR0 _) hK hB hE (hPattern 2 (Or.inl rfl)) (hPattern 3 (Or.inr rfl)) hM₁ hM₂ hM₃
  have hThr : R^2*R^(-δ)=R^(2-δ) := by rw [←Real.rpow_two,←Real.rpow_add hR0] <;> congr 1
  dsimp only at he
  rw [hThr] at he
  refine he.trans_eq ?_
  rw [show (1:ℝ)^2+1+1=3 by norm_num]
  let C : ℝ := ((2:ℝ)^m*4)^(10*(m+1))
  change C*(3*R^(-(2*δ)))/R^(-δ)=3*C*R^(-δ)
  calc
    _ = (3*C)*(R^(-(2*δ))/R^(-δ)) := by ring
    _ = _ := by rw [←Real.rpow_sub hR0,show -(2*δ)- -δ= -δ by ring]

#print axioms native_old_square_power_tail
end
end JSP960.CriticalQuery.FixedSample
