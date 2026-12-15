import BookJointSurvivalRawAsymptotic

/-! Uniform numeric closure of the two-book certificate ledger. A single
envelope works for every positive seed of size at most m, including
both books of any overlap pattern. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity
open Filter
open scoped Topology BigOperators

theorem codeWidth_mono_left {r m : ℕ} (h : r ≤ m) (a D : ℕ) :
    codeWidth r a D ≤ codeWidth m a D := by
  unfold codeWidth
  have h' := Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add h (Nat.mul_le_mul_right D
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (2*a+15) (Nat.add_le_add_right h 1)))))
    (Nat.add_le_add_right h 1)) 1)
  exact_mod_cast h'

theorem two_root_count_le_width (r a D : ℕ) :
    2*(r:ℝ) ≤ codeWidth r a D := by
  unfold codeWidth
  exact_mod_cast (show 2*r ≤ 2*(r+2*((2*a+15)*(r+1))*D+(r+1)+1) from by omega)

noncomputable def normalWidthEnvelope (r a D : ℕ) (p d : ℝ) : ℝ :=
  (27:ℝ)^(2*a+12)*p*(codeWidth r a D)^(normalWidthExp a)*(1+2*d)^(normalDensityExp a)

noncomputable def cappedWidthEnvelope (r a D : ℕ) (p d : ℝ) : ℝ :=
  (27:ℝ)^(2*a+15)*p*(codeWidth r a D)^(cappedWidthExp a)*(1+2*d)^(cappedDensityExp a)

structure WidthConditions (n m a D B s N : ℕ) (p d eta : ℝ)
    (β β' σ ε A K θ : ℝ) : Prop where
  hn : 0 < n
  hp : 0 ≤ p
  hd : 1 ≤ d
  hEta : 0 ≤ eta ∧ eta ≤ 1
  hCal : d = (n:ℝ)*p^2
  hScale : p ≤ (n:ℝ)^(-β)
  hCapScale : (m+1:ℝ)*d*p ≤ (n:ℝ)^(-β')
  hWidth : codeWidth m a D ≤ (n:ℝ)^σ
  hDensity : 1+2*d ≤ (n:ℝ)^ε
  hCandidates : (N:ℝ) ≤ (n:ℝ)^A
  hRoots : (m:ℝ) ≤ K*Real.log n
  hRawDepth : D = 2*s
  hRawWindow : (n:ℝ)^θ ≤ (s:ℝ)
  hRawRows : (3*(B:ℝ))^2 ≤ (s+1:ℝ)/2

noncomputable def rawWidthEnvelope (m s N : ℕ) (d : ℝ) : ℝ :=
  (N:ℝ)*(1+2*d)^m*(1/2:ℝ)^s

theorem chosen_sparse_a4_width_gaps :
    (1/500:ℝ)*(normalWidthExp 4:ℝ)+(1/100000000:ℝ)*(normalDensityExp 4:ℝ) < 1/3 ∧
    (1/500:ℝ)*(cappedWidthExp 4:ℝ)+(1/100000000:ℝ)*(cappedDensityExp 4:ℝ) < 1/4 ∧
    (1/500:ℝ)*2+(1/100000000:ℝ) < 1/3 := by
  norm_num [normalWidthExp,normalDensityExp,cappedWidthExp,cappedDensityExp]

set_option maxHeartbeats 1050000 in
theorem eventually_all_numeric_ledgers_nominal
    (a : ℕ) (m D B s N : ℕ → ℕ) (p d eta C : ℕ → ℝ)
    {β β' σ ε A K θ : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hθ : 0 < θ)
    (hGapN : σ*(normalWidthExp a:ℝ)+ε*(normalDensityExp a:ℝ) < β)
    (hGapC : σ*(cappedWidthExp a:ℝ)+ε*(cappedDensityExp a:ℝ) < β')
    (hGapZ : σ*2+ε < β)
    (hWidth : ∀ᶠ n : ℕ in atTop, WidthConditions n (m n) a (D n) (B n) (s n) (N n)
      (p n) (d n) (eta n) β β' σ ε A K θ)
    (hC : Tendsto C atTop (𝓝 1)) (hC₀ : ∀ᶠ n in atTop, 0 ≤ C n)
    (hEtaM : Tendsto (fun n => (m n:ℝ)*(eta n)) atTop (𝓝 0))
    (εout : ℝ) (hOut : 0 < εout) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0 < r → r ≤ m n → ∀ P : ℝ,
      (P ≤
        C n*(p n)^r*((1+eta n)*benchmark (d n) 1)^r +
        (∑ z : NormalID n r a (D n), (C n*(p n)^normalSize z)*normalPrice (d n) (eta n) z) +
        (∑ z : CappedID n r a (D n) (r+1), (C n*(p n)^cappedSize z)*cappedPrice (d n) (eta n) z) +
        C n*(p n)^(r+(r+1))*(2*(r:ℝ))^(2*(r+1)) +
        C n*(p n)^r*((N n:ℝ)*(3*(B n:ℝ))^(D n)/((D n).factorial:ℝ))) →
      P ≤ (1+εout)*((Real.sqrt (2*(n:ℝ)))⁻¹)^r := by
  let W := fun n => codeWidth (m n) a (D n)
  let L := fun n => 1+2*d n
  let X := fun n => normalWidthEnvelope (m n) a (D n) (p n) (d n)
  let Y := fun n => cappedWidthEnvelope (m n) a (D n) (p n) (d n)
  let Z := fun n => p n*(W n)^2*L n
  let R := fun n => rawWidthEnvelope (m n) (s n) (N n) (d n)
  have hW (n) : 0 ≤ W n := by unfold W codeWidth; positivity
  have hL (n) (hd : 1 ≤ d n) : 0 ≤ L n := by unfold L; linarith
  have hhX : Tendsto X atTop (𝓝 0) := by
    apply nominal_code_cost_limit_from_power (A := X) (p := p) (W := W) (L := L)
      ((27:ℝ)^(2*a+12)) ?_ hGapN ?_ ?_
    · positivity
    · exact hWidth.mono (fun n h => ⟨h.hn,h.hp,hW n,hL n h.hd,h.hScale,h.hWidth,h.hDensity⟩)
    · filter_upwards [hWidth] with n h
      have hL₀ := hL n h.hd
      have hp₀ := h.hp
      have hW₀ := hW n
      unfold X normalWidthEnvelope
      change 0 ≤ (27:ℝ)^(2*a+12)*p n*(W n)^(normalWidthExp a)*(L n)^(normalDensityExp a) ∧ _
      exact ⟨by positivity, le_of_eq (by dsimp only [W,L]; ac_rfl)⟩
  have hMY : Tendsto (fun n => (m n+1:ℝ)*d n*Y n) atTop (𝓝 0) := by
    apply nominal_code_cost_limit_from_power (A := fun n => (m n+1:ℝ)*d n*Y n)
      (p := fun n => (m n+1:ℝ)*d n*p n) (W := W) (L := L) ((27:ℝ)^(2*a+15)) ?_ hGapC ?_ ?_
    · positivity
    · exact hWidth.mono (fun n h =>
        ⟨h.hn,by have := h.hd; have := h.hp; positivity,hW n,hL n h.hd,h.hCapScale,h.hWidth,h.hDensity⟩)
    · filter_upwards [hWidth] with n h
      have hL₀ := hL n h.hd
      have hp₀ := h.hp
      have hW₀ := hW n
      have hd₀ := h.hd
      unfold Y cappedWidthEnvelope
      change 0 ≤ (m n+1:ℝ)*d n*((27:ℝ)^(2*a+15)*p n*(W n)^(cappedWidthExp a)*(L n)^(cappedDensityExp a)) ∧ _
      exact ⟨by positivity, le_of_eq (by dsimp only [W,L]; ac_rfl)⟩
  have hZ₁ : σ*(2:ℕ)+ε*(1:ℕ) < β := by simpa using hGapZ
  have hhZ : Tendsto Z atTop (𝓝 0) := by
    have hz := three_power_cost_to_zero (p := p) (W := W) (L := L) hZ₁
      (hWidth.mono (fun n h => ⟨h.hn,h.hp,hW n,hL n h.hd,h.hScale,h.hWidth,h.hDensity⟩))
    simpa only [Z,pow_one] using hz
  have hhR : Tendsto R atTop (𝓝 0) :=
    raw_product_envelope_tends_zero (N := fun n => (N n:ℝ)) (r := m) (s := s) (L := L) hA hK hε hθ
      (hWidth.mono (fun n h =>
        ⟨Nat.cast_nonneg _,hL n h.hd,h.hCandidates,h.hDensity,h.hRoots,h.hRawWindow⟩))
  have hEta := hWidth.mono (fun _ h => h.hEta.1)
  have hGamma := uniform_nominal_bracket_tends_one C eta X Y Z R d m hEta hC hEtaM hhX hMY hhZ hhR
  have hGt := hGamma.eventually_lt_const (show 1 < 1+εout by linarith)
  have hX1 := hhX.eventually_lt_const (show (0:ℝ) < 1 by norm_num)
  have hY1 := hMY.eventually_lt_const (show (0:ℝ) < 1 by norm_num)
  have hZ1 := hhZ.eventually_lt_const (show (0:ℝ) < 1 by norm_num)
  filter_upwards [hWidth,hC₀,hGt,hX1,hY1,hZ1] with n h hC hnG hnX hnY hnZ
  intro r hr hm P hMain
  have hd : 0 < d n := by have := h.hd; linarith
  have hp := h.hp
  have hLn : 0 ≤ L n := hL n h.hd
  have hWr := codeWidth_mono_left hm a (D n)
  have hWr₀ : 0 ≤ codeWidth r a (D n) := by unfold codeWidth; positivity
  have hYM : Y n ≤ (m n+1:ℝ)*d n*Y n := by
    have hYY : 0 ≤ Y n := by
      change 0 ≤ (27:ℝ)^(2*a+15)*p n*(W n)^(cappedWidthExp a)*(L n)^(cappedDensityExp a)
      have hW₀ := hW n
      positivity
    have hM1 : 1 ≤ (m n+1:ℝ)*d n := by
      exact one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) (m n)]) h.hd
    exact le_mul_of_one_le_left hYY hM1
  have hX : p n*normalExtraFactor n r a (D n) (p n) (d n) (eta n)*(1+2*d n)^(2*a+12) ≤ X n := by
    refine (explicit_normal_cost_power n r a (D n) (p n) (d n) (eta n) hp hd h.hCal h.hEta.1 h.hEta.2).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hWr₀ hWr _) (by positivity)) (by positivity)
  have hY : p n*capExtraFactor n r a (D n) (p n) (d n) (eta n)*(1+2*d n) ≤ Y n := by
    refine (explicit_capped_cost_power n r a (D n) (p n) (d n) (eta n) hp hd h.hCal h.hEta.1 h.hEta.2).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hWr₀ hWr _) (by positivity)) (by positivity)
  have hZ : p n*(2*(r:ℝ))^2*(1+2*d n) ≤ Z n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ((two_root_count_le_width r a (D n)).trans hWr) 2) hp) hLn
  have hR : ((N n:ℝ)*(3*(B n:ℝ))^(D n))/(((D n).factorial:ℝ)*benchmark (d n) 1^r) ≤ R n := by
    rw [h.hRawDepth]
    have hR' := raw_many_starts_relative (benchmark_pos hd.le (by norm_num)) (Nat.cast_nonneg (N n))
      (benchmark_recip_le hd.le) r (s n) hr h.hRawRows
    refine hR'.trans ?_
    unfold R rawWidthEnvelope
    have hLn₁ : 1 ≤ 1+2*d n := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hLn₁ hm) (by positivity)) (by positivity)
  refine (normalized_ledger_nominal_uniform n r a (D n) (B n) (N n) (m n) hm h.hn hC hp hd
    h.hEta.1 h.hCal hX hnX hY (hYM.trans hnY.le) hZ hnZ.le hR hMain).trans ?_
  exact mul_le_mul_of_nonneg_right hnG.le (by positivity)

end JSP960.BookJointSurvival.Timeline

