module

public import BookJointSurvivalRawAsymptotic
@[expose] public section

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

section NumericLedgerClose
set_option maxRecDepth 20000
set_option maxHeartbeats 1050000
private theorem numericLedgerPoint (n m a D B s N : ℕ) (p d eta C x y z w g εout : ℝ)
    {β β' σ ε A K θ : ℝ} (h : WidthConditions n m a D B s N p d eta β β' σ ε A K θ)
    (hx : x = normalWidthEnvelope m a D p d) (hy : y = cappedWidthEnvelope m a D p d)
    (hz : z = p*(codeWidth m a D)^2*(1+2*d)) (hw : w = rawWidthEnvelope m s N d)
    (hC : 0 ≤ C)
    (hg : g = C*((1+eta)^m*(1+x/(1-x))+
      (m+1:ℝ)*d*y+z+w)) (hnG : g < 1+εout)
    (hnX : x < 1) (hnY : y ≤ 1) (hnZ : z ≤ 1) :
  ∀ r : ℕ, 0 < r → r ≤ m → ∀ P : ℝ,
    (P ≤
      C*(p)^r*((1+eta)*benchmark (d) 1)^r +
      (∑ z : NormalID n r a (D), (C*(p)^normalSize z)*normalPrice (d) (eta) z) +
      (∑ z : CappedID n r a (D) (r+1), (C*(p)^cappedSize z)*cappedPrice (d) (eta) z) +
      C*(p)^(r+(r+1))*(2*(r:ℝ))^(2*(r+1)) +
      C*(p)^r*((N:ℝ)*(3*(B:ℝ))^(D)/((D).factorial:ℝ))) →
    P ≤ (1+εout)*((Real.sqrt (2*(n:ℝ)))⁻¹)^r := by
  intro r hr hm P hMain
  have hd : 0 < d := by have := h.hd; linarith
  have hp := h.hp
  have hLn : 0 ≤ 1+2*d := by linarith [h.hd]
  have hWr := codeWidth_mono_left hm a (D)
  have hWr₀ : 0 ≤ codeWidth r a (D) := by unfold codeWidth; positivity
  have hX : p*normalExtraFactor n r a (D) (p) (d) (eta)*(1+2*d)^(2*a+12) ≤ x := by
    rw [hx]
    refine (explicit_normal_cost_power n r a (D) (p) (d) (eta) hp hd h.hCal h.hEta.1 h.hEta.2).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hWr₀ hWr _) (by positivity)) (by positivity)
  have hY : p*capExtraFactor n r a (D) (p) (d) (eta)*(1+2*d) ≤ y := by
    rw [hy]
    refine (explicit_capped_cost_power n r a (D) (p) (d) (eta) hp hd h.hCal h.hEta.1 h.hEta.2).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hWr₀ hWr _) (by positivity)) (by positivity)
  have hZ : p*(2*(r:ℝ))^2*(1+2*d) ≤ z := by
    rw [hz]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ((two_root_count_le_width r a (D)).trans hWr) 2) hp) hLn
  have hR : ((N:ℝ)*(3*(B:ℝ))^(D))/(((D).factorial:ℝ)*benchmark (d) 1^r) ≤ w := by
    rw [h.hRawDepth]
    have hR' := raw_many_starts_relative (benchmark_pos hd.le (by norm_num)) (Nat.cast_nonneg (N))
      (benchmark_recip_le hd.le) r (s) hr h.hRawRows
    refine hR'.trans ?_
    rw [hw]
    unfold rawWidthEnvelope
    have hLn₁ : 1 ≤ 1+2*d := by linarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hLn₁ hm) (by positivity)) (by positivity)
  have hUpper : P ≤ C*((1+eta)^(m)*(1+x/(1-x))+
      (m+1:ℝ)*d*y+z+w)*((Real.sqrt (2*(n:ℝ)))⁻¹)^r := by
    refine normalized_ledger_nominal_uniform n r a (D) (B) (N) (m) hm
      (P:=P) (C:=C) (p:=p) (d:=d) (eta:=eta) (X:=x) (Y:=y) (Z:=z) (R:=w)
      h.hn hC hp hd
      h.hEta.1 h.hCal ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact hX
    · exact hnX
    · exact hY
    · exact hnY
    · exact hZ
    · exact hnZ
    · exact hR
    · exact hMain
  refine hUpper.trans ?_
  rw [← hg]
  exact mul_le_mul_of_nonneg_right hnG.le (by positivity)

private theorem numericLedgerEventually (a : ℕ) (m D B s N : ℕ → ℕ)
    (p d eta C X Y Z R G : ℕ → ℝ) (εout : ℝ) {β β' σ ε A K θ : ℝ}
    (hx : ∀ n, X n = normalWidthEnvelope (m n) a (D n) (p n) (d n))
    (hy : ∀ n, Y n = cappedWidthEnvelope (m n) a (D n) (p n) (d n))
    (hz : ∀ n, Z n = p n*(codeWidth (m n) a (D n))^2*(1+2*d n))
    (hw : ∀ n, R n = rawWidthEnvelope (m n) (s n) (N n) (d n))
    (hg : ∀ n, G n = C n*((1+eta n)^(m n)*(1+X n/(1-X n))+(m n+1:ℝ)*d n*Y n+Z n+R n))
    (hWidth : ∀ᶠ n : ℕ in atTop, WidthConditions n (m n) a (D n) (B n) (s n) (N n)
      (p n) (d n) (eta n) β β' σ ε A K θ)
    (hC : ∀ᶠ n in atTop, 0 ≤ C n) (hG : ∀ᶠ n in atTop, G n < 1+εout)
    (hX : ∀ᶠ n in atTop, X n < 1) (hY : ∀ᶠ n in atTop, Y n ≤ 1)
    (hZ : ∀ᶠ n in atTop, Z n ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0 < r → r ≤ m n → ∀ P : ℝ,
      (P ≤
        C n*(p n)^r*((1+eta n)*benchmark (d n) 1)^r +
        (∑ z : NormalID n r a (D n), (C n*(p n)^normalSize z)*normalPrice (d n) (eta n) z) +
        (∑ z : CappedID n r a (D n) (r+1), (C n*(p n)^cappedSize z)*cappedPrice (d n) (eta n) z) +
        C n*(p n)^(r+(r+1))*(2*(r:ℝ))^(2*(r+1)) +
        C n*(p n)^r*((N n:ℝ)*(3*(B n:ℝ))^(D n)/((D n).factorial:ℝ))) →
      P ≤ (1+εout)*((Real.sqrt (2*(n:ℝ)))⁻¹)^r := by
  refine (hWidth.and (hC.and (hG.and (hX.and (hY.and hZ))))).mono ?_
  intro n hAll
  rcases hAll with ⟨h,hnC,hnG,hnX,hnY,hnZ⟩
  exact numericLedgerPoint n (m n) a (D n) (B n) (s n) (N n) (p n) (d n) (eta n) (C n)
    (X n) (Y n) (Z n) (R n) (G n) εout h (hx n) (hy n) (hz n) (hw n) hnC (hg n) hnG hnX hnY hnZ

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
      exact ⟨by positivity, le_of_eq (by simp only [mul_assoc]; rfl)⟩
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
      have hAssoc (A d k p w l : ℝ) : A*d*(k*p*w*l) = k*((A*d*p)*w*l) := by ring
      exact ⟨by positivity, le_of_eq (hAssoc (m n+1) (d n) ((27:ℝ)^(2*a+15)) (p n)
        ((W n)^(cappedWidthExp a)) ((L n)^(cappedDensityExp a)))⟩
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
  let G (n : ℕ) := C n*((1+eta n)^(m n)*(1+X n/(1-X n))+(m n+1:ℝ)*d n*Y n+Z n+R n)
  have hGamma : Tendsto G atTop (𝓝 1) := uniform_nominal_bracket_tends_one C eta X Y Z R d m hEta hC hEtaM hhX hMY hhZ hhR
  have hGt : ∀ᶠ n : ℕ in atTop, G n < 1+εout := hGamma.eventually_lt_const (show 1 < 1+εout by linarith)
  have hX1 : ∀ᶠ n : ℕ in atTop, X n < 1 := hhX.eventually_lt_const (show (0:ℝ) < 1 by norm_num)
  have hY0 : Tendsto Y atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMY
    · filter_upwards [hWidth] with n h
      have hp₀ := h.hp
      have hW₀ := hW n
      have hL₀ := hL n h.hd
      change 0 ≤ (27:ℝ)^(2*a+15)*p n*(W n)^(cappedWidthExp a)*(L n)^(cappedDensityExp a)
      positivity
    · filter_upwards [hWidth] with n h



      have hYY : 0 ≤ Y n := by
        have hW₀ := hW n
        have hp₀ := h.hp
        have hL₀ := hL n h.hd
        change 0 ≤ (27:ℝ)^(2*a+15)*p n*(W n)^(cappedWidthExp a)*(L n)^(cappedDensityExp a)
        positivity
      have hM1 : 1 ≤ (m n+1:ℝ)*d n :=
        one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) (m n)]) h.hd
      exact le_mul_of_one_le_left hYY hM1
  have hY1 : ∀ᶠ n : ℕ in atTop, Y n ≤ 1 :=
    hY0.eventually_le_const (show (0:ℝ) < 1 by norm_num)
  have hZ1 : ∀ᶠ n : ℕ in atTop, Z n ≤ 1 :=
    (hhZ.eventually_lt_const (show (0:ℝ) < 1 by norm_num)).mono (fun _ hz => le_of_lt hz)
  exact numericLedgerEventually a m D B s N p d eta C X Y Z R G εout
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    hWidth hC₀ hGt hX1 hY1 hZ1

































































end NumericLedgerClose
end JSP960.BookJointSurvival.Timeline

