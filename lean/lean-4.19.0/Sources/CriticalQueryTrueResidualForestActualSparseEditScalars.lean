module

public import CriticalQueryTrueResidualForestActualChordSmallShapes0795
public import CriticalQueryTrueResidualForestActualShapeEnergy0795
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Filter JSP960.BookJointSurvival.Timeline FixedSample
open scoped Topology
noncomputable section

theorem forest_actual_sparse_edit_scalars (C : ℝ) (hC : 0≤C) :
    ∀ᶠ n : ℕ in atTop,
    let r := √(n:ℝ)
    ∀ (N D B₁ B₂ K v w : ℝ),
    r^2/8≤N → r/32≤D → D≤2*r → 0≤B₁ → B₁≤2*r → 0≤B₂ → B₂≤r^(1/200:ℝ) →
    0≤K → K≤r^(21/50:ℝ) → 0≤v → v≤r^(-93/100:ℝ) → 0≤w → w≤r^(1/100:ℝ) →
    let p := D/N
    let u := max (B₁*(2/N)) (B₂*(5/(3*(D/2))))
    let δ := 744*w^2*v
    let e := C*r^(-17/20:ℝ)
    p≤16/r ∧ p≤1 ∧ K≤r ∧ K^2*p≤r^(-3/20:ℝ) ∧ K^2*p≤1/2 ∧
    u≤r^(-9/10:ℝ) ∧ K^2*u≤1 ∧ δ≤r^(-9/10:ℝ) ∧ e*K≤1/2 := by
  have Hab (c a b : ℝ) (h : a<b) :
      ∀ᶠ n : ℕ in atTop,c*(√(n:ℝ))^a≤(√(n:ℝ))^b := by
    simp only [native_sqrt_power_to_population]
    exact eventual_const_rpow_absorption (c:=c) (show a/2<b/2 by linarith only [h])
  filter_upwards [Hab 16 (-4/25) (-3/20) (by norm_num),Hab 32 (-4/25) 0 (by norm_num),
    Hab 32 (-1) (-9/10) (by norm_num),Hab 108 (-199/200) (-9/10) (by norm_num),
    Hab 744 (-91/100) (-9/10) (by norm_num),Hab (2*C) (-43/100) 0 (by norm_num),
    eventually_ge_atTop (256:ℕ)] with n h1 h2 h3 h4 h5 h6 hn
  dsimp only
  intro N D B₁ B₂ K v w hN hD hDU hB1 hB1U hB2 hB2U hK hKU hv hvU hw hwU
  let r := √(n:ℝ)
  have hr16 : 16≤r := by
    have hh := Real.sqrt_le_sqrt (show (256:ℝ)≤n by exact_mod_cast hn)
    simpa only [r,show √(256:ℝ)=16 by rw [show (256:ℝ)=16^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤16)]]
      using hh
  have hr1 : 1≤r := by linarith only [hr16]
  have hr0 : 0<r := zero_lt_one.trans_le hr1
  have hNp : 0<N := (by positivity : 0<r^2/8).trans_le hN
  have hDp : 0<D := (by positivity : 0<r/32).trans_le hD
  let p := D/N
  have hp : 0≤p := div_nonneg hDp.le hNp.le
  have hpU : p≤16/r := by
    refine ((div_le_div_of_nonneg_right hDU hNp.le).trans
      (div_le_div_of_nonneg_left (by positivity : 0≤2*r) (by positivity : 0<r^2/8) hN)).trans_eq ?_
    field_simp; ring
  have hp1 : p≤1 := hpU.trans ((div_le_iff₀ hr0).mpr (by simpa only [one_mul] using hr16))
  have hK' : K≤r := hKU.trans (by simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le hr1 (show (21/50:ℝ)≤1 by norm_num))
  have hKK : K^2≤r^(21/25:ℝ) := by
    have h := pow_le_pow_left₀ hK hKU 2
    rw [←Real.rpow_mul_natCast hr0.le] at h
    convert h using 1; congr 1; norm_num
  have hKp : K^2*p≤16*r^(-4/25:ℝ) := by
    refine (mul_le_mul hKK hpU hp (by positivity)).trans_eq ?_
    rw [show (16:ℝ)/r=16*r^(-1:ℝ) by rw [Real.rpow_neg_one,div_eq_mul_inv],show r^(21/25:ℝ)*(16*r^(-1:ℝ))=
      16*(r^(21/25:ℝ)*r^(-1:ℝ)) by ring,←Real.rpow_add hr0]
    congr 1; norm_num
  let u := max (B₁*(2/N)) (B₂*(5/(3*(D/2))))
  have hu : u≤r^(-9/10:ℝ) := by
    apply max_le
    · have ht : 2/N≤2/(r^2/8) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hN
      have hu := mul_le_mul hB1U ht (by positivity : 0≤2/N) (by positivity : 0≤2*r)
      have he : 2*r*(2/(r^2/8))=32*r^(-1:ℝ) := by rw [Real.rpow_neg_one]; field_simp; ring
      rw [he] at hu
      exact hu.trans h3
    · have h32 : r/64≤D/2 := by linarith only [hD]
      have ht : 5/(3*(D/2))≤5/(3*(r/64)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [h32])
      have hh : 5/(3*(r/64))≤108/r := by
        have hh : 5/(3*(r/64))=((320/3:ℝ)/r) := by field_simp; ring
        rw [hh]
        exact div_le_div_of_nonneg_right (by norm_num) hr0.le
      have hu := mul_le_mul hB2U (ht.trans hh) (by positivity : 0≤5/(3*(D/2))) (by positivity : 0≤r^(1/200:ℝ))
      have he : r^(1/200:ℝ)*(108/r)=108*r^(-199/200:ℝ) := by
        rw [show (108:ℝ)/r=108*r^(-1:ℝ) by rw [Real.rpow_neg_one,div_eq_mul_inv],show r^(1/200:ℝ)*(108*r^(-1:ℝ))=
          108*(r^(1/200:ℝ)*r^(-1:ℝ)) by ring,←Real.rpow_add hr0]
        congr 1; norm_num
      rw [he] at hu
      exact hu.trans h4
  have hu0 : 0≤u := (by positivity : 0≤B₁*(2/N)).trans (le_max_left _ _)
  have hKu : K^2*u≤1 := by
    refine (mul_le_mul hKK hu hu0 (by positivity)).trans ?_
    rw [←Real.rpow_add hr0]
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num : (21/25:ℝ)+(-9/10)≤0)
  have hdelt : 744*w^2*v≤r^(-9/10:ℝ) := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hw hwU 2) hvU hv
      (by positivity : 0≤(r^(1/100:ℝ))^2)) (show (0:ℝ)≤744 by norm_num)
    change 744*(w^2*v)≤744*((r^(1/100:ℝ))^2*r^(-93/100:ℝ)) at h
    rw [←Real.rpow_mul_natCast hr0.le,←Real.rpow_add hr0,
      show (1/100:ℝ)*(2:ℕ)+(-93/100) = -91/100 by norm_num] at h
    rw [←mul_assoc] at h
    exact h.trans h5
  have hJK : C*r^(-17/20:ℝ)*K≤1/2 := by
    refine (mul_le_mul_of_nonneg_left hKU (show 0≤C*r^(-17/20:ℝ) by positivity)).trans ?_
    rw [mul_assoc,←Real.rpow_add hr0,show (-17/20:ℝ)+(21/50) = -43/100 by norm_num]
    rw [Real.rpow_zero] at h6
    have hh : 2*(C*r^(-43/100:ℝ))≤1 := by simpa only [mul_assoc] using h6
    linarith only [hh]
  have hKp2 : K^2*p≤1/2 := by rw [Real.rpow_zero] at h2; exact hKp.trans (by linarith only [h2])
  exact ⟨hpU,hp1,hK',hKp.trans h1,hKp2,hu,hKu,hdelt,hJK⟩

#print axioms forest_actual_sparse_edit_scalars
end
end JSP960.CriticalQuery.Predictable
