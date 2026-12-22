module

public import TrueFourCycleThreeGateStoppedAnnealed
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.WitnessMass
noncomputable section

def directDirtySeries (N q D η : ℝ) (S : ℕ) : ℝ :=
  (1+2*D)^76*q^(S+3)*(2*N*27^19*((S+2:ℕ):ℝ)^19*2^22)*
   (((S+2:ℕ):ℝ)^22*((22:ℕ).factorial:ℝ)*Real.exp 1*
     Real.exp (Real.exp 1*(27^3*3*N)*q^2*((114:ℝ)*(1+η)^2*timeBudget D)))

def directDirtySeriesConst (c : ℝ) (L : ℕ) : ℝ :=
  (2*(27:ℝ)^19*8^19*2^22)*(8^22*((22:ℕ).factorial:ℝ)*3)*
    (9:ℝ)^(180000000+76)*3^(L+4)*c^(4-L)

set_option maxHeartbeats 1500000 in
/-- The intrinsic all-off dirty term is charged only on a live internal
face. Its pinned chord supplies the missing half power. Keep the genuine
tiny cutoff exponent 2e-10 here; replacing this by the coarse universal
wheel allowance 1/8000 would badly overcharge the exponent. -/
theorem direct_dirty_with_live_chord_rate
    (N q p D η c : ℝ) (S L : ℕ)
    (hN : 1≤N) (hq : 0≤q) (hq₁ : q≤1) (hp : 0≤p) (hc : 0≤c)
    (hD : 0<D) (hη : 0≤η) (hη₁ : η≤3)
    (hL : L≤4) (hS : S≤6) (hChord : L+1≤S)
    (hPool : N*q^2≤(11/10:ℝ)*D)
    (hDu : D≤4*N^(2/10000000000:ℝ))
    (hCut : q≤3*N^(-(1:ℝ)/2+1/10000000000))
    (hTerm : p≤c*N^(-(1:ℝ)/2)) :
    N^4*p^(4-L)*directDirtySeries N q D η S ≤
      directDirtySeriesConst c L*N^(21/20:ℝ) := by
  have hn : 0<N := by linarith
  have he : Real.exp 1≤3 := by
    have h := Real.exp_bound' (x:=(1:ℝ)) (n:=3) (by norm_num) le_rfl (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial_succ] at h
    linarith
  have hη₂ : (1+η)^2≤16 := by
    have hh : 0≤(4-(1+η))*(4+(1+η)) := mul_nonneg (by linarith) (by positivity)
    nlinarith
  have hLog : 0≤Real.log (1+2*D) := Real.log_nonneg (by linarith)
  have hTime : 0≤timeBudget D := div_nonneg hLog (by positivity)
  have hFactor :
      Real.exp 1*(27^3*3*N)*q^2*((114:ℝ)*(1+η)^2)≤360000000*D := by
    calc
      _ = Real.exp 1*(27^3*3)*(N*q^2)*(114*(1+η)^2) := by ring
      _ ≤ 3*(27^3*3)*((11/10)*D)*(114*16) := by gcongr
      _ ≤ _ := by linarith
  have hExp :
      Real.exp (Real.exp 1*(27^3*3*N)*q^2*(114*(1+η)^2*timeBudget D))≤
        (1+2*D)^180000000 := by
    calc
      _ ≤ Real.exp ((360000000*D)*timeBudget D) := by
        apply Real.exp_le_exp.mpr
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right hFactor hTime
      _ = Real.exp ((180000000:ℝ)*Real.log (1+2*D)) := by
        unfold timeBudget
        congr 1
        field_simp [hD.ne']
        ring
      _ = _ := by
        rw [show (180000000:ℝ)=((180000000:ℕ):ℝ) by norm_num,Real.exp_natCast_mul,
          Real.exp_log (by positivity)]
  unfold directDirtySeriesConst
  generalize hR : (180000000 : ℕ) = R at hExp ⊢
  have hSq : ((S+2:ℕ):ℝ)≤8 := by exact_mod_cast (show S+2≤8 by omega)
  have hqp : q^(S+3)≤q^(L+4) :=
    pow_le_pow_of_le_one hq hq₁ (by omega)
  let K : ℝ := (2*(27:ℝ)^19*8^19*2^22)*(8^22*((22:ℕ).factorial:ℝ)*3)
  let r := (R+76:ℕ)
  have hW : directDirtySeries N q D η S≤
      K*N*q^(L+4)*(1+2*D)^r := by
    unfold directDirtySeries
    calc
      _ ≤ (1+2*D)^76*q^(L+4)*(2*N*27^19*8^19*2^22)*
        (8^22*((22:ℕ).factorial:ℝ)*3*(1+2*D)^R) := by
          apply mul_le_mul _ _ (by positivity) (by positivity)
          · gcongr
          · exact mul_le_mul (by gcongr) hExp (Real.exp_pos _).le (by positivity)
      _ = _ := by dsimp only [K,r]; rw [pow_add (1+2*D) R 76]; ac_rfl
  let ζ : ℝ := 2/10000000000
  have hz : 1≤N^ζ := by
    rw [←Real.rpow_zero N]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num [ζ])
  have hWD : 1+2*D≤9*N^ζ := by dsimp [ζ] at hz ⊢; linarith
  have hW' : (1+2*D)^r≤(9:ℝ)^r*N^(ζ*(r:ℝ)) := by
    calc
      _ ≤ (9*N^ζ)^r := pow_le_pow_left₀ (by positivity) hWD _
      _ = _ := by rw [mul_pow,Real.rpow_mul_natCast hn.le]
  have hexp :
      (4:ℝ)+1+(-(1:ℝ)/2+1/10000000000)*((L+4:ℕ):ℝ)+
        (-(1:ℝ)/2)*((4-L:ℕ):ℝ)+ζ*(r:ℝ)≤21/20 := by
    dsimp only [r]; rw [←hR]; interval_cases L <;> norm_num [ζ]
  let a : ℝ := -(1:ℝ)/2+1/10000000000
  let b : ℝ := -(1:ℝ)/2
  calc
    _ ≤ N^4*p^(4-L)*(K*N*q^(L+4)*(1+2*D)^r) :=
      mul_le_mul_of_nonneg_left hW (by positivity)
    _ ≤ N^4*(c*N^b)^(4-L)*(K*N*(3*N^a)^(L+4)*((9:ℝ)^r*N^(ζ*(r:ℝ)))) := by
      gcongr
    _ = (K*9^r*3^(L+4)*c^(4-L))*N^((4:ℝ)+1+
        a*((L+4:ℕ):ℝ)+b*((4-L:ℕ):ℝ)+ζ*(r:ℝ)) := by
      rw [mul_pow,mul_pow,←Real.rpow_mul_natCast hn.le,←Real.rpow_mul_natCast hn.le]
      rw [Real.rpow_add hn,Real.rpow_add hn,Real.rpow_add hn,Real.rpow_add hn,Real.rpow_one]
      rw [←Real.rpow_natCast N 4, Nat.cast_ofNat]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN hexp) (by dsimp only [K]; positivity)

#print axioms direct_dirty_with_live_chord_rate
end
end JSP960.TrueFourCycle
