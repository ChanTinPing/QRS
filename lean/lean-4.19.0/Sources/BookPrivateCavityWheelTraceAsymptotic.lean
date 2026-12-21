module

public import BookPrivateCavityPhysicalWheelTrace
public import BookPrivateCavityWheelAsymptotic
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Asymptotics
open scoped BigOperators

noncomputable def wheelTraceConstant (j : ℕ) (C : ℝ) : ℝ :=
  let k : ℕ := 2^(j+1)
  (k:ℝ)^k * (2^(2^j) + C * 2^k)

theorem wheelTrace_degenerate_budget (j : ℕ) {X D C : ℝ}
    (hD : 0 < D)
    (hSize : X ≤ D^(2^j-1)) :
    ((2^(j+1):ℕ):ℝ)^(2^(j+1)) *
      (X*(2*D)^(2^j) + C*2^(2^(j+1))*D^(2^(j+1)-1))/D^(2^(j+1))
        ≤ wheelTraceConstant j C / D := by
  let l := 2^j
  let k := 2^(j+1)
  have hl : 0 < l := by dsimp [l]; positivity
  have hk : k = l+l := by simp [k,l,pow_succ,Nat.mul_two]
  have hkill : (l-1)+l = k-1 := by omega
  have hkill' : k-1+1 = k := by omega
  have htree : X*(2*D)^l ≤ 2^l*D^(k-1) := by
    calc
      _ ≤ D^(l-1)*(2*D)^l := mul_le_mul_of_nonneg_right hSize (by positivity)
      _ = _ := by
        rw [mul_pow,← hkill, pow_add]
        ring
  change (k:ℝ)^k*(X*(2*D)^l+C*2^k*D^(k-1))/D^k ≤ _
  apply (div_le_iff₀ (pow_pos hD k)).mpr
  have hDk : D^k = D^(k-1)*D := by rw [← pow_succ,hkill']
  calc
    _ ≤ (k:ℝ)^k*(2^l*D^(k-1)+C*2^k*D^(k-1)) :=
      mul_le_mul_of_nonneg_left (add_le_add_left htree _) (by positivity)
    _ = _ := by
      unfold wheelTraceConstant
      change _ = (k:ℝ)^k*(2^l+C*2^k)/D * D^k
      rw [hDk]
      field_simp [hD.ne']


theorem wheelTrace_row_decay (j : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    2*δ*(∑ i ∈ Finset.range (2^j),(1+δ)^i) ≤ 2*((2^j:ℕ):ℝ)*2^(2^j)*δ := by
  have hh : (∑ i ∈ Finset.range (2^j),(1+δ)^i) ≤ ((2^j:ℕ):ℝ)*2^(2^j) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (2^j), (2:ℝ)^(2^j) := by
        apply Finset.sum_le_sum
        intro i hi
        exact (pow_le_pow_left₀ (by linarith) (by linarith : 1+δ≤2) i).trans
          (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hi).le)
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ 2*δ*(((2^j:ℕ):ℝ)*2^(2^j)) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

theorem eventually_wheel_trace_budget (j : ℕ) {C a s : ℝ}
    (hC : 0 ≤ C) (ha : 0 < a) (has : a ≤ s)
    (hsize : 1 ≤ s*((2^j-1:ℕ):ℝ)) :
    ∀ᶠ x : ℝ in atTop, ∀ D η δ : ℝ,
      x^s ≤ D → η ≤ x^(-a) → 0 ≤ δ → δ ≤ x^(-a) →
      η + ((2^(j+1):ℕ):ℝ)^(2^(j+1)) *
        (x*(2*D)^(2^j) + C*2^(2^(j+1))*D^(2^(j+1)-1))/D^(2^(j+1)) +
      2*δ*(∑ i ∈ Finset.range (2^j),(1+δ)^i) ≤
        (x^(-a/(2*((2^(j+1):ℕ):ℝ))))^(2^(j+1)) := by
  let l := 2^j
  let k := 2^(j+1)
  let W := wheelTraceConstant j C
  let B := 1+W+2*(l:ℝ)*2^l
  have hW : 0 ≤ W := by unfold W wheelTraceConstant; positivity
  have he := (tendsto_rpow_atTop (show 0 < a/2 by linarith)).eventually_ge_atTop B
  filter_upwards [he,eventually_ge_atTop (1:ℝ)] with x hxB hx D η δ hD hη hδ0 hδ
  have hx0 : 0 < x := by linarith
  have ha0 : 0 < x^a := Real.rpow_pos_of_pos hx0 _
  have hDx : x^a ≤ D := (Real.rpow_le_rpow_of_exponent_le hx has).trans hD
  have hD0 : 0 < D := ha0.trans_le hDx
  have hinv : D⁻¹ ≤ x^(-a) := by rw [Real.rpow_neg hx0.le]; exact inv_anti₀ ha0 hDx
  have hsize' : x ≤ D^(l-1) := by
    calc
      x = x^(1:ℝ) := (Real.rpow_one x).symm
      _ ≤ x^(s*((l-1:ℕ):ℝ)) := Real.rpow_le_rpow_of_exponent_le hx hsize
      _ = (x^s)^(l-1) := by rw [Real.rpow_mul hx0.le,Real.rpow_natCast]
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) hD _
  have hδ1 : δ ≤ 1 := hδ.trans (by
    rw [← Real.rpow_zero x]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith))
  have hDeg := wheelTrace_degenerate_budget j (C:=C) hD0 hsize'
  have hRow := wheelTrace_row_decay j hδ0 hδ1
  have hh : W/D ≤ W*x^(-a) := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv hW
  have hδ' := mul_le_mul_of_nonneg_left hδ (show 0 ≤ 2*(l:ℝ)*2^l by positivity)
  have hb : B*x^(-a) ≤ x^(-a/2) := by
    have h := mul_le_mul_of_nonneg_right hxB (Real.rpow_nonneg hx0.le (-a))
    rwa [← Real.rpow_add hx0, show a/2 + -a = -a/2 by ring] at h
  have hk0 : 0 < (k:ℝ) := by unfold k; positivity
  have hkPow : (x^(-a/(2*(k:ℝ))))^k = x^(-a/2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    congr 1
    field_simp [hk0.ne']

  rw [hkPow]
  change _ ≤ x^(-a/2)
  refine le_trans ?_ hb
  unfold B
  change _ ≤ (1+W+2*(l:ℝ)*2^l)*x^(-a)
  change W / D ≤ W*x^(-a) at hh
  rw [show W = wheelTraceConstant j C from rfl] at hh ⊢
  dsimp only [l] at hδ' ⊢
  linarith only [hη,hDeg,hh,hRow,hδ']

theorem eventually_wheel_trace_budget_8192 {C a : ℝ} (hC : 0 ≤ C)
    (ha : 0 < a) (hA : a ≤ 1/1000) :
    ∀ᶠ x : ℝ in atTop, ∀ D η δ : ℝ,
      x^(1/1000:ℝ) ≤ D → η ≤ x^(-a) → 0 ≤ δ → δ ≤ x^(-a) →
      η + (8192:ℝ)^8192 *
        (x*(2*D)^4096 + C*2^8192*D^8191)/D^8192 +
      2*δ*(∑ i ∈ Finset.range 4096,(1+δ)^i) ≤
        (x^(-a/16384))^8192 := by
  have h := eventually_wheel_trace_budget 12 hC ha hA
    (by norm_num : 1 ≤ (1/1000:ℝ)*((2^12-1:ℕ):ℝ))
  simp only [show (12:ℕ)+1=13 by rfl, show (2:ℕ)^13=8192 by rfl,
    show (2:ℕ)^12=4096 by rfl, show (8192:ℕ)-1=8191 by rfl,
    Nat.cast_ofNat,show (2:ℝ)*8192=16384 by norm_num] at h
  exact h

end JSP960.BookPrivateCavity

