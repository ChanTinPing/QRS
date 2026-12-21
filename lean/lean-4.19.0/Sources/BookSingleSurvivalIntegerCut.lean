module

public import BookSingleSurvivalThinCutNumerics
public import CodegreeAsymptotic
@[expose] public section

/-! # Rounding the thin cut to an actual number of accepted deletions -/
namespace JSP960.BookSingleSurvival.IntegerCut
open Filter Topology
open ThinCutNumerics OffPathEnvelope PrefixCompletion
open scoped Topology
noncomputable section

def chosenCut (m₀ target : ℝ) : ℕ := ⌊m₀*(1-target)/3⌋₊

def residualFraction (m₀ : ℝ) (cut : ℕ) : ℝ := (m₀-3*(cut:ℝ))/m₀

/-- The actual accepted-index rounding loses at most three edges.
This is not a continuous target density substituted for a cutoff. -/
theorem residual_fraction_matches_target (m₀ target : ℝ)
    (hm : 0 < m₀) (ht : 0 < target) (ht₁ : target ≤ 1) :
    0 < m₀-3*(chosenCut m₀ target:ℝ) ∧
      target ≤ residualFraction m₀ (chosenCut m₀ target) ∧
      residualFraction m₀ (chosenCut m₀ target) < target+3/m₀ := by
  let x := m₀*(1-target)/3
  have hx : 0 ≤ x := by
    unfold x
    exact div_nonneg (mul_nonneg hm.le (sub_nonneg.mpr ht₁)) (by norm_num)
  have hf : (chosenCut m₀ target:ℝ) ≤ x := Nat.floor_le hx
  have hf' : x < (chosenCut m₀ target:ℝ)+1 := Nat.lt_floor_add_one _
  have hLo : target*m₀ ≤ m₀-3*(chosenCut m₀ target:ℝ) := by
    dsimp [x] at hf
    linarith
  have hHi : m₀-3*(chosenCut m₀ target:ℝ) < target*m₀+3 := by
    dsimp [x] at hf'
    linarith
  refine ⟨(mul_pos ht hm).trans_le hLo,(le_div_iff₀ hm).mpr hLo,?_⟩
  unfold residualFraction
  apply (div_lt_iff₀ hm).mpr
  convert hHi using 1
  field_simp

def polynomialTarget (eta : ℝ) (n : ℕ) : ℝ := (n:ℝ)^(eta-(1:ℝ)/2)

def actualCut (eta : ℝ) (n : ℕ) : ℕ :=
  chosenCut (n.choose 2:ℝ) (polynomialTarget eta n)

def actualFraction (eta : ℝ) (n : ℕ) : ℝ :=
  residualFraction (n.choose 2:ℝ) (actualCut eta n)

def actualCodegreeTarget (eta : ℝ) (n : ℕ) : ℝ := (n:ℝ)*(actualFraction eta n)^2

theorem integer_cut_polynomial_corridor {eta : ℝ} (hEta : 0 ≤ eta) (hThin : eta ≤ 1/2)
    {n : ℕ} (hn : 12 ≤ n) :
    polynomialTarget eta n ≤ actualFraction eta n ∧
    actualFraction eta n ≤ 2*(n:ℝ)^eta/(n:ℝ)^((1:ℝ)/2) ∧
    (n:ℝ)^(2*eta) ≤ actualCodegreeTarget eta n ∧
    actualCodegreeTarget eta n ≤ 4*((n:ℝ)^eta)^2 := by
  have hn' : (12:ℝ) ≤ n := by exact_mod_cast hn
  have hn₁ : (1:ℝ) ≤ n := by linarith
  have hnp : (0:ℝ) < n := by linarith
  have hP := Real.rpow_pos_of_pos hnp (eta-(1:ℝ)/2)
  have hP1 : polynomialTarget eta n ≤ 1 := by
    unfold polynomialTarget
    exact Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by linarith)
  have hm : 0 < (n.choose 2:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
  obtain ⟨_,hLo,hHi⟩ := residual_fraction_matches_target _ (polynomialTarget eta n) hm hP hP1
  have hp' : (n:ℝ)^(-1:ℝ) ≤ polynomialTarget eta n := by
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)
  have hRound : 3/(n.choose 2:ℝ) ≤ polynomialTarget eta n := by
    apply le_trans _ hp'
    rw [Real.rpow_neg_one,Nat.cast_choose_two]
    have hN1 : 0 < (n:ℝ)-1 := by linarith
    apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)*((n:ℝ)-1)/2)).mpr
    have he : (n:ℝ)⁻¹*((n:ℝ)*((n:ℝ)-1)/2) = ((n:ℝ)-1)/2 := by field_simp
    rw [he]
    linarith
  have hHi' : actualFraction eta n ≤ 2*polynomialTarget eta n := by
    change actualFraction eta n < polynomialTarget eta n + 3/(n.choose 2:ℝ) at hHi
    linarith
  have hActualPos : 0 ≤ actualFraction eta n := hP.le.trans hLo
  have hident : (n:ℝ)*(polynomialTarget eta n)^2 = (n:ℝ)^(2*eta) := by
    unfold polynomialTarget
    rw [←Real.rpow_mul_natCast hnp.le]
    calc
      _ = (n:ℝ)^((1:ℝ)+(eta-(1:ℝ)/2)*(2:ℕ)) := by rw [Real.rpow_add hnp,Real.rpow_one]
      _ = _ := by congr 1; push_cast; ring
  refine ⟨hLo,?_,?_,?_⟩
  · have hp := hHi'
    unfold polynomialTarget at hp
    rw [Real.rpow_sub hnp] at hp
    simpa only [mul_div_assoc] using hp
  · unfold actualCodegreeTarget
    rw [←hident]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hP.le hLo _) hnp.le
  · unfold actualCodegreeTarget
    calc
      _ ≤ (n:ℝ)*(2*polynomialTarget eta n)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hActualPos hHi' 2) hnp.le
      _ = 4*((n:ℝ)*polynomialTarget eta n^2) := by ring
      _ = 4*(n:ℝ)^(2*eta) := by rw [hident]
      _ = _ := by
        rw [←Real.rpow_mul_natCast hnp.le]
        congr 2
        push_cast
        ring

def witnessDepth (n : ℕ) : ℕ := ⌈(Real.log (n:ℝ))^2⌉₊

theorem eventual_integer_cut_long_budget {eta : ℝ} (hEta : 0 ≤ eta) (hThin : eta ≤ 1/2) (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, longBudget (actualCodegreeTarget eta n) K (witnessDepth n) ≤ actualFraction eta n := by
  let C := Real.log (2/((3:ℝ)/4)^2) + ((3+4*K:ℕ):ℝ)*(Real.log 9+2*eta)+(1:ℝ)/2
  have hz := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (12:ℕ),hz.eventually_ge_atTop (1:ℝ),
    hz.eventually_ge_atTop (C/Real.log 2)] with n hn hl1 hLC
  obtain ⟨hpLo,_,hDLo,hDHi⟩ := integer_cut_polynomial_corridor hEta hThin hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hP := (Real.rpow_pos_of_pos hn' (eta-(1:ℝ)/2)).trans_le hpLo
  have hD : 0 ≤ actualCodegreeTarget eta n := (Real.rpow_nonneg hn'.le _).trans hDLo
  let l := Real.log (n:ℝ)
  let X := (n:ℝ)^eta
  let A := ((3+4*K:ℕ):ℝ)
  change 1 ≤ l at hl1
  change C/Real.log 2 ≤ l at hLC
  have hX : 1 ≤ X := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) hEta
  have hX0 : 0 < X := by linarith
  have hl0 : 0 ≤ l := by change 1 ≤ l at hl1; linarith
  have hs : scale (actualCodegreeTarget eta n) ≤ 9*X^2 := by
    unfold scale
    have h := one_le_pow₀ hX (n:=2)
    change actualCodegreeTarget eta n ≤ 4*X^2 at hDHi
    linarith
  have hsl := Real.log_le_log (scale_pos hD) hs
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hsl
  have hLX : Real.log X = eta*l := by unfold X l; rw [Real.log_rpow hn']
  rw [hLX] at hsl
  norm_num at hsl
  have hB1 : Real.log (scale (actualCodegreeTarget eta n)) ≤ (Real.log 9+2*eta)*l := by
    have hLL := mul_le_mul_of_nonneg_left hl1 (by exact (Real.log_pos (by norm_num) : 0 < Real.log 9).le)
    change Real.log 9*1 ≤ Real.log 9*l at hLL
    nlinarith only [hsl,hLL]
  have hp := Real.log_le_log (Real.rpow_pos_of_pos hn' (eta-(1:ℝ)/2)) hpLo

  rw [Real.log_rpow hn'] at hp
  have hB2 : -Real.log (actualFraction eta n) ≤ (1:ℝ)/2*l := by
    nlinarith only [hp,mul_nonneg hEta hl0]
  have hConst : 0 ≤ Real.log (2/((3:ℝ)/4)^2) := Real.log_nonneg (by norm_num)
  have hLC' := (div_le_iff₀ hlog2).mp hLC
  have hLLC := mul_le_mul_of_nonneg_right hLC' hl0
  have hDepth : l^2 ≤ (witnessDepth n:ℝ) := Nat.le_ceil _
  apply logarithmic_depth_pays_long _ _ hD hP K (witnessDepth n)
  calc
    _ ≤ C*l := by
      have hM := mul_le_mul_of_nonneg_left hB1 (show 0 ≤ A by unfold A; positivity)
      have hConst' := mul_le_mul_of_nonneg_left hl1 hConst
      calc
        _ = Real.log (2/((3:ℝ)/4)^2)*1 + A*Real.log (scale (actualCodegreeTarget eta n)) +
            (-Real.log (actualFraction eta n)) := by unfold A; ring
        _ ≤ Real.log (2/((3:ℝ)/4)^2)*l + A*((Real.log 9+2*eta)*l) + (1:ℝ)/2*l :=
          add_le_add (add_le_add hConst' hM) hB2
        _ = C*l := by unfold C A; ring
    _ ≤ l^2*Real.log 2 := by
      convert hLLC using 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hDepth hlog2.le


theorem witness_cap_polylog {n : ℕ} (hn : 1 ≤ Real.log (n:ℝ)) :
    ((6*witnessDepth n+5:ℕ):ℝ) ≤ 17*(Real.log (n:ℝ))^2 := by
  have h := Nat.ceil_lt_add_one (sq_nonneg (Real.log (n:ℝ)))
  have hh := one_le_pow₀ hn (n:=2)
  unfold witnessDepth
  push_cast
  linarith

/-- The log-density and live-edge inputs of the spread multiplier
are automatic at the actual integer cutoff. -/
theorem integer_cut_log_and_edges {eta : ℝ} (hEta : 0 ≤ eta) (hThin : eta ≤ 1/2)
    {n : ℕ} (hn : 12 ≤ n) :
    let m₀ := (n.choose 2:ℝ)
    let m := m₀-3*(actualCut eta n:ℝ)
    (n:ℝ)^((1:ℝ)/2) ≤ m ∧ 0 ≤ Real.log m₀-Real.log m ∧
      Real.log m₀-Real.log m ≤ (1:ℝ)/2*Real.log (n:ℝ) := by
  intro m₀ m
  have hN : (12:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  have hn₁ : (1:ℝ) ≤ n := by linarith
  have hm₀ : 0 < m₀ := by
    change (0:ℝ) < (n.choose 2:ℝ)
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n)
  obtain ⟨hp,_,_,_⟩ := integer_cut_polynomial_corridor hEta hThin hn
  have hp₀ := (Real.rpow_pos_of_pos hn' (eta-(1:ℝ)/2)).trans_le hp
  have hLow : (n:ℝ)⁻¹ ≤ actualFraction eta n := by
    rw [←Real.rpow_neg_one]
    exact (Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith : -1≤eta-1/2)).trans hp
  have hmEq : actualFraction eta n = m/m₀ := rfl
  rw [hmEq] at hLow
  have hm' := (le_div_iff₀ hm₀).mp hLow
  have hHalf : (n:ℝ)⁻¹*m₀ = ((n:ℝ)-1)/2 := by
    unfold m₀
    rw [Nat.cast_choose_two]
    field_simp
  rw [hHalf] at hm'
  have hmP : 0 < m := (show 0 < ((n:ℝ)-1)/2 by linarith only [hN]).trans_le hm'
  have hmLe : m ≤ m₀ := by unfold m; linarith [Nat.cast_nonneg (α:=ℝ) (actualCut eta n)]
  have hSqrt : (n:ℝ)^((1:ℝ)/2) ≤ ((n:ℝ)-1)/2 := by
    rw [←Real.sqrt_eq_rpow]
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by linarith,?_⟩
    nlinarith [mul_nonneg hn'.le (show 0 ≤ (n:ℝ)-6 by linarith)]
  refine ⟨hSqrt.trans hm',sub_nonneg.mpr (Real.log_le_log hmP hmLe),?_⟩
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hn' (eta-(1:ℝ)/2)) hp
  rw [Real.log_rpow hn',hmEq,Real.log_div hmP.ne' hm₀.ne'] at hl
  have hLn0 := Real.log_nonneg hn₁
  nlinarith only [hl,mul_nonneg hEta hLn0]


end
end JSP960.BookSingleSurvival.IntegerCut

