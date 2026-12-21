module

public import Response.SATSign.FaceTailFinish
@[expose] public section

namespace Response.SATSign
open Set Finset

theorem power_oneLipschitz {x y : ℝ} (hx : 0≤x) (hxy : x≤y) (hy : y≤1) (n : ℕ) :
    y^n-x^n≤(n:ℝ)*(y-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hD := sub_nonneg.2 (pow_le_pow_left₀ hx hxy n)
    have h₁ := mul_le_of_le_one_left hD hy
    have h₂ := mul_le_of_le_one_left (sub_nonneg.2 hxy) (pow_le_one₀ hx (hxy.trans hy) (n:=n))
    push_cast
    rw [pow_succ,pow_succ,show y^n*y-x^n*x=(y^n-x^n)*y+x^n*(y-x) by ring]
    nlinarith only [h₁,h₂,ih]

/-- The exact chord cost of the rational part of the high-pressure mesh. -/
theorem highRatio_chord {x y a b : ℝ} (hx : 0≤x) (hy : 0≤y)
    (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    let z := a*x+b*y
    z/(1+z)≤a*(x/(1+x))+b*(y/(1+y))+a*b*(y-x)^2 := by
  let z := a*x+b*y
  have hz : 0≤z := by unfold z; positivity
  have hD : 1≤(1+x)*(1+y)*(1+z) := by
    calc
      1 = 1*1*1 := by norm_num
      _ ≤ (1+x)*(1+y)*(1+z) := by gcongr <;> linarith
  have hD' : 0<(1+x)*(1+y)*(1+z) := (by norm_num : (0:ℝ)<1).trans_le hD
  have he : z/(1+z)-(a*(x/(1+x))+b*(y/(1+y))) =
      a*b*(y-x)^2/((1+x)*(1+y)*(1+z)) := by
    have hx' : 1+x≠0 := by positivity
    have hy' : 1+y≠0 := by positivity
    have hz' : 1+z≠0 := by positivity
    field_simp [hx',hy',hz']
    unfold z
    linear_combination -(a*x^2*(1+y)+b*y^2*(1+x))*hab
  have h := div_le_self (show 0≤a*b*(y-x)^2 by positivity) hD
  linarith only [he,h]

/-- Pay the polynomial chord directly. Convexity handles the chord
average of 1-x² and 1-y²; the missing height costs only n times its
exact quadratic increment. -/
theorem highPower_chord {x y a b : ℝ} (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1)
    (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) (n : ℕ) :
    let z := a*x+b*y
    (1-z^2)^n≤a*(1-x^2)^n+b*(1-y^2)^n+(n:ℝ)*(a*b*(y-x)^2) := by
  let z := a*x+b*y
  let u := 1-x^2
  let v := 1-y^2
  let w := a*u+b*v
  have hz : z∈Icc (0:ℝ) 1 := by simpa [z,smul_eq_mul] using convex_Icc (0:ℝ) 1 hx hy ha hb hab
  have hu : 0≤u := sub_nonneg.2 (pow_le_one₀ hx.1 hx.2)
  have hv : 0≤v := sub_nonneg.2 (pow_le_one₀ hy.1 hy.2)
  have hw : 0≤w := by unfold w; positivity
  have H : 1-z^2=w+a*b*(y-x)^2 := by
    unfold w z u v
    linear_combination -(a*x^2+b*y^2+1)*hab
  have hf := (convexOn_pow (𝕜:=ℝ) n).2 (show u∈Set.Ici (0:ℝ) from hu) (show v∈Set.Ici (0:ℝ) from hv) ha hb hab
  simp only [smul_eq_mul] at hf
  change w^n≤a*u^n+b*v^n at hf
  have hL := power_oneLipschitz hw (show w≤1-z^2 by rw [H]; exact le_add_of_nonneg_right (by positivity))
    (sub_le_self 1 (sq_nonneg z)) n
  change (1-z^2)^n≤a*u^n+b*v^n+_
  linarith only [hL,hf,H,congrArg (fun r : ℝ=>(n:ℝ)*r) H]

variable {ι : Type*}

noncomputable def highMesh (A : ℝ) (U : ι→ℝ) (degree : ι→ℕ)
    (I : Finset ι) (x : ℝ) : ℝ :=
  A*(x/(1+x))+∑ i∈I,U i*(1-x^2)^(degree i)

theorem highMesh_pair (I : Finset ι) (U : ι→ℝ) (degree : ι→ℕ) {A x y a b : ℝ}
    (hA : 0≤A) (hU : ∀ i∈I,0≤U i)
    (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) :
    highMesh A U degree I (a*x+b*y) ≤
      a*highMesh A U degree I x+b*highMesh A U degree I y+
        a*b*(y-x)^2*(A+∑ i∈I,U i*(degree i:ℝ)) := by
  let w := a*b*(y-x)^2
  have h₀ := mul_le_mul_of_nonneg_left (highRatio_chord hx.1 hy.1 ha hb hab) hA
  have h₁ := sum_le_sum (s:=I) fun i hi=>
    mul_le_mul_of_nonneg_left (highPower_chord hx hy ha hb hab (degree i)) (hU i hi)
  unfold highMesh
  calc
    _ ≤ A*(a*(x/(1+x))+b*(y/(1+y))+w)+
       ∑ i∈I,U i*(a*(1-x^2)^degree i+b*(1-y^2)^degree i+(degree i:ℝ)*w) :=
      add_le_add h₀ h₁
    _ = _ := by
      simp only [mul_add,sum_add_distrib]
      have hs₁ (k : ℝ) (f : ι→ℝ) : (∑ i∈I,U i*(k*f i))=k*∑ i∈I,U i*f i := by
        rw [mul_sum]
        exact sum_congr rfl (fun i _=>by ring)
      have hs₂ : (∑ i∈I,U i*((degree i:ℝ)*w))=w*∑ i∈I,U i*(degree i:ℝ) := by
        rw [mul_sum]
        exact sum_congr rfl (fun i _=>by ring)
      rw [hs₁,hs₁,hs₂]
      unfold w
      ring

theorem highMesh_interval (I : Finset ι) (U : ι→ℝ) (degree : ι→ℕ) {A x y z h : ℝ}
    (hA : 0≤A) (hU : ∀ i∈I,0≤U i)
    (hx : x∈Icc (0:ℝ) 1) (hy : y∈Icc (0:ℝ) 1) (hz : z∈Icc x y)
    (_hh : 0≤h) (hxy : y-x≤h) :
    highMesh A U degree I z≤max (highMesh A U degree I x) (highMesh A U degree I y)+
      (h^2/4)*(A+∑ i∈I,U i*(degree i:ℝ)) := by
  let P := A+∑ i∈I,U i*(degree i:ℝ)
  have hP : 0≤P := add_nonneg hA (sum_nonneg fun i hi=>mul_nonneg (hU i hi) (by positivity))
  by_cases hEq : x=y
  · have hz' : z=x := le_antisymm (hz.2.trans hEq.ge) hz.1
    rw [hz',hEq,max_self]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) hP)
  · have hd : 0<y-x := sub_pos.2 (lt_of_le_of_ne (hz.1.trans hz.2) hEq)
    let b := (z-x)/(y-x)
    let a := 1-b
    have hb : 0≤b := div_nonneg (sub_nonneg.2 hz.1) hd.le
    have hb' : b≤1 := (div_le_one hd).2 (sub_le_sub_right hz.2 _)
    have ha : 0≤a := sub_nonneg.2 hb'
    have hab : a+b=1 := by unfold a; ring
    have he : a*x+b*y=z := by unfold a b; field_simp [hd.ne']; ring
    have H := highMesh_pair I U degree hA hU hx hy ha hb hab
    rw [he] at H
    have hMax := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left (highMesh A U degree I x) (highMesh A U degree I y)) ha)
      (mul_le_mul_of_nonneg_left (le_max_right (highMesh A U degree I x) (highMesh A U degree I y)) hb)
    rw [← add_mul,hab,one_mul] at hMax
    have hab' : a*b≤1/4 := by unfold a; nlinarith only [sq_nonneg (b-1/2)]
    have hP2 : a*b*(y-x)^2≤h^2/4 := by
      have hh₂ := pow_le_pow_left₀ hd.le hxy 2
      have hv := mul_le_mul hab' hh₂ (sq_nonneg _) (by norm_num : 0≤(1/4:ℝ))
      linarith only [hv]
    exact H.trans (add_le_add hMax (mul_le_mul_of_nonneg_right hP2 hP))

end Response.SATSign
