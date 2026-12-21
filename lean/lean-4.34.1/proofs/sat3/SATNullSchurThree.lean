module

public import SATSelectedNullSpectrum
@[expose] public section

/-! The exact scalar order-three Schur comparison over the full unit interval. -/

noncomputable section
namespace Response.SATSign
open Set

def nullSchurP₃ {K : Type*} [Field K] (q : K) : K :=
  (25+116*q-52*q^2+11*q^3)/100

def nullSchurOrderThree {K : Type*} [Field K] (q : K) : K :=
  (1280036/100000)*(277/1000)*(69/1000+
    (109/1000)*(100*q/(6+94*q))^3+(62/1000)*(100*q/(48+52*q))^3)

private theorem nullSchurP₃_mono {x y : ℝ} (hx : 0≤x) (hxy : x≤y) (hy : y≤1) :
    nullSchurP₃ x≤nullSchurP₃ y := by
  have hQ : 0≤116-52*(x+y)+11*(x^2+x*y+y^2) := by
    nlinarith only [hxy,hy,sq_nonneg x,sq_nonneg y,mul_nonneg hx (hx.trans hxy)]
  unfold nullSchurP₃
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) hQ]

private theorem schurFraction_mono {x y a b : ℝ} (hx : 0≤x) (hxy : x≤y)
    (ha : 0<a) (hb : 0≤b) : 100*x/(a+b*x)≤100*y/(a+b*y) := by
  have hA := add_pos_of_pos_of_nonneg ha (mul_nonneg hb hx)
  have hB := add_pos_of_pos_of_nonneg ha (mul_nonneg hb (hx.trans hxy))
  apply (div_le_div_iff₀ hA hB).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) ha.le]

private theorem nullSchurOrderThree_mono {x y : ℝ} (hx : 0≤x) (hxy : x≤y) :
    nullSchurOrderThree x≤nullSchurOrderThree y := by
  have h₁ := pow_le_pow_left₀ (show 0≤100*x/(6+94*x) by positivity)
    (schurFraction_mono hx hxy (a:=6) (b:=94) (by norm_num) (by norm_num)) 3
  have h₂ := pow_le_pow_left₀ (show 0≤100*x/(48+52*x) by positivity)
    (schurFraction_mono hx hxy (a:=48) (b:=52) (by norm_num) (by norm_num)) 3
  unfold nullSchurOrderThree
  linarith only [h₁, h₂]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem nullSchurThreeChecks : ∀ i : Fin 2000,
    nullSchurOrderThree (((i.val:ℚ)+1)/2000) ≤ (9999/10000)*nullSchurP₃ ((i.val:ℚ)/2000) := by
  decide +kernel

private theorem schurCell {q : ℝ} (hq : q∈Icc (0:ℝ) 1) :
    ∃ i : Fin 2000, (i.val:ℝ)/2000≤q ∧ q≤((i.val:ℝ)+1)/2000 := by
  have H : ∃ j : ℕ, q≤(j:ℝ)/2000 := ⟨2000, by norm_num; exact hq.2⟩
  let j := Nat.find H
  have h₁ : q≤(j:ℝ)/2000 := Nat.find_spec H
  have h₂ : j≤2000 := Nat.find_min' H (by norm_num; exact hq.2)
  by_cases hj : j=0
  · have hq₀ : q≤0 := by simpa only [hj, Nat.cast_zero, zero_div] using h₁
    exact ⟨0, by norm_num; exact hq.1, by norm_num; linarith only [hq₀]⟩
  let i := j-1
  have hij : i<j := by unfold i; omega
  have his : i+1=j := by unfold i; omega
  have hL : (i:ℝ)/2000≤q := (lt_of_not_ge (Nat.find_min H hij)).le
  have hcast : (i:ℝ)+1=(j:ℝ) := by
    calc
      _ = ((i+1:ℕ):ℝ) := by simp only [Nat.cast_add, Nat.cast_one]
      _ = _ := congrArg (fun n : ℕ=>(n:ℝ)) his
  have hU : q≤((i:ℝ)+1)/2000 := by rwa [hcast]
  exact ⟨⟨i, by omega⟩, hL, hU⟩

/-- Both endpoints of each interval are evaluated exactly in the kernel.
Their monotonicity enforces the comparison at every real argument. -/
theorem nullSchurThree_scalar {q : ℝ} (hq : q∈Icc (0:ℝ) 1) :
    nullSchurOrderThree q≤0.9999*nullSchurP₃ q := by
  obtain ⟨i,hL,hU⟩ := schurCell hq
  have hi := nullSchurThreeChecks i
  have hQ : ((nullSchurOrderThree (((i.val:ℚ)+1)/2000):ℚ):ℝ) ≤
      (((9999/10000)*nullSchurP₃ ((i.val:ℚ)/2000):ℚ):ℝ) := by exact_mod_cast hi
  unfold nullSchurOrderThree nullSchurP₃ at hQ
  push_cast at hQ
  have hB : nullSchurOrderThree (((i.val:ℝ)+1)/2000) ≤ 0.9999*nullSchurP₃ ((i.val:ℝ)/2000) := by
    unfold nullSchurOrderThree nullSchurP₃
    convert hQ using 1
    norm_num
  exact (nullSchurOrderThree_mono hq.1 hU).trans (hB.trans
    (mul_le_mul_of_nonneg_left (nullSchurP₃_mono (by positivity) hL hq.2) (by norm_num)))

end Response.SATSign
