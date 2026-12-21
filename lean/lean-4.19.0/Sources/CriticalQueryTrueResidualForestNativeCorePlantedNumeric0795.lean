module

public import CriticalQueryTrueResidualForestNativeCorePlantedLocalGood
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open scoped Classical
noncomputable section

theorem forest_planted_cost_scale_0795 (R A n L K d B N q J : ℝ)
    (hR : 1≤R) (hA : 0≤A) (hn : 0≤n) (hnU : n≤A*R^(41/100:ℝ))
    (hL : 0≤L) (hLU : L≤A*R^(41/100:ℝ))
    (hK : 0≤K) (hKU : K≤A*R^(41/100:ℝ))
    (hd : 0≤d) (hdU : d≤2*R) (hB : 0≤B) (hBU : B≤R^(1/200:ℝ))
    (hN : R^2/4≤N) (hq : 0≤q) (hqU : q≤4/R) :
    let u := (L+q*n*d)/N
    let b := K+n*B
    n*(8*d/N+4*d*(q+u)^2+32*((d*u)^2+(q*b)^2+J^2))≤
      (320*A+20736*A^3)*R^(-59/100:ℝ)+
      167936*A^3*R^(-19/25:ℝ)+32*A*(J*R^(41/200:ℝ))^2 := by
  dsimp only
  let u := (L+q*n*d)/N
  let b := K+n*B
  let T := R^(41/100:ℝ)
  let O := R^(1/200:ℝ)
  have hRp : 0<R := zero_lt_one.trans_le hR
  have hT0 : 0≤T := by unfold T; positivity
  have hO1 : 1≤O := Real.one_le_rpow hR (by norm_num)
  have hTR : T≤R := by
    unfold T
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hR (show (41/100:ℝ)≤1 by norm_num)
  have hN0 : 0<N := (by positivity : 0<R^2/4).trans_le hN
  have hqd : q*d≤8 := by
    have H := mul_le_mul hqU hdU hd (by positivity)
    have h : 4/R*(2*R)=8 := by field_simp; ring
    rwa [h] at H
  have hQ : q*n*d≤8*(A*T) := by
    rw [mul_right_comm q n d]
    exact mul_le_mul hqd hnU hn (by norm_num)
  have hu : 0≤u := by unfold u; positivity
  have hU : u≤36*A*T/R^2 := by
    unfold u
    have hAdd : L+q*n*d≤9*(A*T) := by linarith only [hLU,hQ]
    refine (div_le_div_of_nonneg_right hAdd hN0.le).trans ?_
    have h := div_le_div_of_nonneg_left (show 0≤9*(A*T) by positivity) (by positivity) hN
    exact h.trans_eq (by field_simp; ring)
  have hU' : u≤36*A/R := by
    apply hU.trans
    calc
      _ ≤ 36*A*R/R^2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hTR (by positivity)) (sq_nonneg R)
      _ = _ := by field_simp; ring
  have hDU : d*u≤72*A*T/R := by
    exact (mul_le_mul hdU hU hu (by positivity)).trans_eq (by field_simp; ring)
  have hb : 0≤b := by unfold b; positivity
  have hBO : b≤2*A*T*O := by
    have h := mul_le_mul hnU hBU hB (by positivity : 0≤A*T)
    have h' := mul_le_mul_of_nonneg_left hO1 (by positivity : 0≤A*T)
    change _≤A*T*O at h
    unfold b
    linarith only [h,h',hKU]
  have hQB : q*b≤8*A*T*O/R := by
    exact (mul_le_mul hqU hBO hb (by positivity)).trans_eq (by ring)
  have hdN : 8*d/N≤64/R := by
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdU (by norm_num : (0:ℝ)≤8)) hN0.le
    refine h1.trans ((div_le_div_of_nonneg_left (show 0≤8*(2*R) by positivity) (by positivity) hN).trans_eq ?_)
    field_simp; ring
  have hqS : q+u≤(4+36*A)/R := by
    rw [add_div]
    exact add_le_add hqU hU'
  have hqS₂ : (q+u)^2≤(32+2592*A^2)/R^2 := by
    refine (pow_le_pow_left₀ (add_nonneg hq hu) hqS 2).trans ?_
    rw [div_pow]
    apply div_le_div_of_nonneg_right _ (sq_nonneg R)
    nlinarith only [sq_nonneg (36*A-4)]
  have hRate : 4*d*(q+u)^2≤(256+20736*A^2)/R := by
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hdU (by norm_num : (0:ℝ)≤4))
      hqS₂ (sq_nonneg _) (by positivity)).trans_eq (by field_simp; ring)
  have hCost₁ : 8*d/N+4*d*(q+u)^2≤(320+20736*A^2)/R := by
    exact (add_le_add hdN hRate).trans_eq (by ring)
  have hSize : 32*((d*u)^2+(q*b)^2)≤167936*A^2*(T*O/R)^2 := by
    have hT' := mul_le_mul_of_nonneg_left hO1 (by positivity : 0≤72*A*T/R)
    have hD' : d*u≤72*A*(T*O/R) := by
      refine hDU.trans ((le_of_eq (mul_one (72*A*T/R)).symm).trans (hT'.trans_eq ?_))
      ring
    have hQ' : q*b≤8*A*(T*O/R) := hQB.trans_eq (by ring)
    nlinarith only [pow_le_pow_left₀ (mul_nonneg hd hu) hD' 2,
      pow_le_pow_left₀ (mul_nonneg hq hb) hQ' 2]
  have hId1 : T/R=R^(-59/100:ℝ) := by
    unfold T
    rw [show R^(41/100:ℝ)/R=R^(41/100:ℝ)/R^(1:ℝ) by rw [Real.rpow_one],←Real.rpow_sub hRp]
    congr 1
    norm_num
  have hId2 : T*(T*O/R)^2=R^(-19/25:ℝ) := by
    unfold T O
    rw [show R^(41/100:ℝ)*R^(1/200:ℝ)/R=(R^(41/100:ℝ)*R^(1/200:ℝ))/R^(1:ℝ) by rw [Real.rpow_one],
      ←Real.rpow_add hRp,←Real.rpow_sub hRp,←Real.rpow_mul_natCast hRp.le,←Real.rpow_add hRp]
    congr 1
    norm_num
  have hId3 : T*J^2=(J*R^(41/200:ℝ))^2 := by
    rw [mul_pow,←Real.rpow_mul_natCast hRp.le]
    unfold T
    norm_num
    ring
  change n*(8*d/N+4*d*(q+u)^2+32*((d*u)^2+(q*b)^2+J^2))≤_
  have h1 : n*(8*d/N+4*d*(q+u)^2)≤(320*A+20736*A^3)*R^(-59/100:ℝ) := by
    have hC : 0≤8*d/N+4*d*(q+u)^2 := by positivity
    exact (mul_le_mul hnU hCost₁ hC (by positivity : 0≤A*T)).trans_eq (by rw [←hId1]; ring)
  have h2 : n*(32*((d*u)^2+(q*b)^2))≤167936*A^3*R^(-19/25:ℝ) := by
    exact (mul_le_mul hnU hSize (by positivity) (by positivity : 0≤A*T)).trans_eq (by rw [←hId2]; ring)
  have h3 : n*(32*J^2)≤32*A*(J*R^(41/200:ℝ))^2 := by
    exact (mul_le_mul_of_nonneg_right hnU (show 0≤32*J^2 by positivity)).trans_eq (by rw [←hId3]; ring)
  linarith only [h1,h2,h3]

#print axioms forest_planted_cost_scale_0795
end
end JSP960.CriticalQuery.FixedSample
