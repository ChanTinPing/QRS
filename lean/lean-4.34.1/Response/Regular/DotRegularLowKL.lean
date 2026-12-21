module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
@[expose] public section

noncomputable section
open Real
namespace Response.Regular.LowDegree

def klTerm (x y : ℝ) : ℝ := x * log x - x * log y

def berKL (z p : ℝ) : ℝ := klTerm z p + klTerm (1-z) (1-p)

theorem klTerm_scale {x y u v : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hu : 0 < u) (hv : 0 < v) :
    u * klTerm (x/u) (y/v) = klTerm x y - x * log (u/v) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [klTerm]
  · unfold klTerm
    rw [Real.log_div h.ne' hu.ne',Real.log_div hy.ne' hv.ne',Real.log_div hu.ne' hv.ne']
    field_simp
    ring

theorem klTerm_scale_same {x y s : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hs : 0 < s) :
    klTerm (s*x) (s*y) = s * klTerm x y := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [klTerm]
  · unfold klTerm
    rw [Real.log_mul hs.ne' h.ne',Real.log_mul hs.ne' hy.ne']
    ring

theorem klTerm_upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    klTerm x y ≤ x*(x/y-1) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [klTerm]
  · have b := Real.log_le_sub_one_of_pos (div_pos h hy)
    rw [Real.log_div h.ne' hy.ne'] at b
    unfold klTerm
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left b hx

theorem klTerm_sqrt_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    2*x-2*√x*√y ≤ klTerm x y := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [klTerm]
  · have rx := Real.sqrt_pos.2 h
    have ry := Real.sqrt_pos.2 hy
    have b := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos ry rx)) (show 0 ≤ 2*x by positivity)
    rw [Real.log_div ry.ne' rx.ne',Real.log_sqrt hy.le,Real.log_sqrt hx] at b
    have e : x * (√y / √x) = √x * √y := by
      rw [← mul_div_assoc]
      apply (div_eq_iff rx.ne').2
      linear_combination -√y * Real.sq_sqrt hx
    unfold klTerm
    have bb : 2*x*(√y/√x-1) = 2*(x*(√y/√x))-2*x := by ring
    rw [bb,e] at b
    nlinarith


theorem berKL_upper {z p : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (hp : 0 < p) (hp1 : p < 1) :
    berKL z p ≤ (z-p)^2/(p*(1-p)) := by
  unfold berKL
  calc
    _ ≤ z*(z/p-1)+(1-z)*((1-z)/(1-p)-1) :=
      add_le_add (klTerm_upper hz hp) (klTerm_upper (sub_nonneg.mpr hz1) (by linarith))
    _ = _ := by field_simp [hp.ne',show 1-p ≠ 0 by linarith]; ring

theorem berKL_lower {z p : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (hp : 0 < p) (hp1 : p < 1) :
    (z-p)^2/4 ≤ berKL z p := by
  have s1 := Real.sq_sqrt hz
  have s2 := Real.sq_sqrt hp.le
  have s3 := Real.sq_sqrt (sub_nonneg.mpr hz1)
  have s4 := Real.sq_sqrt (by linarith : 0 ≤ 1-p)
  have h1 := klTerm_sqrt_lower hz hp
  have h2 := klTerm_sqrt_lower (sub_nonneg.mpr hz1) (by linarith : 0 < 1-p)
  have r1 : √z ≤ 1 := by nlinarith [Real.sqrt_nonneg z]
  have r2 : √p ≤ 1 := by nlinarith [Real.sqrt_nonneg p]
  have sumpos : 0 ≤ √z + √p := by positivity
  have sqsum : (√z+√p)^2 ≤ 4 := by nlinarith [mul_nonneg sumpos (show 0 ≤ 2- (√z+√p) by linarith)]
  have b := mul_le_mul_of_nonneg_left sqsum (sq_nonneg (√z-√p))
  have id1 : (z-p)^2 = (√z-√p)^2*(√z+√p)^2 := by
    rw [← mul_pow]
    congr 1
    nlinarith
  unfold berKL
  rw [id1]
  nlinarith [sq_nonneg (√(1-z)-√(1-p))]


theorem berKL_thinning_chain {z p s : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hs1 : s < 1) :
    let u := 1-s+s*z
    let v := 1-s+s*p
    s*berKL z p - berKL (s*(1-z)) (s*(1-p)) =
      u*berKL (s*z/u) (s*p/v) := by
  dsimp only
  let u := 1-s+s*z
  let v := 1-s+s*p
  change s*berKL z p - berKL (s*(1-z)) (s*(1-p)) = u*berKL (s*z/u) (s*p/v)
  have hc : 0 < 1-s := by linarith
  have hu : 0 < u := add_pos_of_pos_of_nonneg hc (mul_nonneg hs.le hz)
  have hv : 0 < v := add_pos hc (mul_pos hs hp)
  have eu : 1-s*z/u = (1-s)/u := by
    field_simp [hu.ne']; dsimp [u]; ring
  have ev : 1-s*p/v = (1-s)/v := by
    field_simp [hv.ne']; dsimp [v]; ring
  have cu : 1-s*(1-z) = u := by dsimp [u]; ring
  have cv : 1-s*(1-p) = v := by dsimp [v]; ring
  have lu : klTerm u v = u*log (u/v) := by
    unfold klTerm
    rw [Real.log_div hu.ne' hv.ne',mul_sub]
  simp only [berKL,cu,cv,eu,ev,mul_add]
  rw [klTerm_scale_same (sub_nonneg.mpr hz1) (sub_pos.mpr hp1) hs,
    klTerm_scale (mul_nonneg hs.le hz) (mul_pos hs hp) hu hv,
    klTerm_scale hc.le hc hu hv,klTerm_scale_same hz hp hs,lu]
  simp only [klTerm,sub_self]
  dsimp [u]
  ring

theorem berKL_thinning_strict {z p s : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hp : 0 < p) (hp1 : p < 1) (hs : 0 < s) (hs1 : s < 1) :
    berKL z p + berKL (s*(1-z)) (s*(1-p))/s ≤
      (2 - s*(1-s)^2*p*(1-p)/4) * berKL z p := by
  let u := 1-s+s*z
  let v := 1-s+s*p
  have c : 0 < 1-s := by linarith
  have hu : 0 < u := add_pos_of_pos_of_nonneg c (mul_nonneg hs.le hz)
  have hv : 0 < v := add_pos c (mul_pos hs hp)
  have u1 : u ≤ 1 := by dsimp [u]; nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hz1)]
  have v1 : v ≤ 1 := by dsimp [v]; nlinarith [mul_nonneg hs.le (show 0 ≤ 1-p by linarith)]
  have uu : s*z/u ≤ 1 := (div_le_iff₀ hu).2 (by dsimp [u]; linarith)
  have vv : s*p/v < 1 := (div_lt_iff₀ hv).2 (by dsimp [v]; linarith)
  have e : s*z/u-s*p/v = s*(1-s)*(z-p)/(u*v) := by
    field_simp [hu.ne',hv.ne']; dsimp [u,v]; ring
  have a := berKL_lower (div_nonneg (mul_nonneg hs.le hz) hu.le) uu
    (div_pos (mul_pos hs hp) hv) vv
  have b := berKL_thinning_chain hz hz1 hp hp1 hs hs1
  change s*berKL z p-berKL (s*(1-z)) (s*(1-p)) =
    u*berKL (s*z/u) (s*p/v) at b
  have h : u*v^2 ≤ 1 := by
    calc
      _ ≤ 1*v^2 := mul_le_mul_of_nonneg_right u1 (sq_nonneg _)
      _ ≤ 1 := by nlinarith [mul_nonneg hv.le (show 0 ≤ 1-v by linarith)]
  have r : u*((s*z/u-s*p/v)^2/4) =
      (s*(1-s)*(z-p))^2/4/(u*v^2) := by
    rw [e]
    field_simp [hu.ne',hv.ne']
  have q : (s*(1-s)*(z-p))^2/4 ≤
      (s*(1-s)*(z-p))^2/4/(u*v^2) := by
    apply (le_div_iff₀ (mul_pos hu (pow_pos hv _))).2
    simpa using mul_le_mul_of_nonneg_left h (show 0 ≤ (s*(1-s)*(z-p))^2/4 by positivity)
  have q2 := q.trans (r.symm ▸ mul_le_mul_of_nonneg_left a hu.le)
  rw [← b] at q2
  have k := berKL_upper hz hz1 hp hp1
  have k' := (le_div_iff₀ (mul_pos hp (sub_pos.mpr hp1))).1 k
  have p' := mul_le_mul_of_nonneg_left k' (show 0 ≤ (s*(1-s))^2/4 by positivity)
  have q3 := p'.trans (show (s*(1-s))^2/4*(z-p)^2 ≤ _ by
    convert q2 using 1
    ring)
  have ueq : s * (berKL z p + berKL (s*(1-z)) (s*(1-p))/s) =
      s * berKL z p + berKL (s*(1-z)) (s*(1-p)) := by
    field_simp [hs.ne']
  apply le_of_mul_le_mul_left _ hs
  rw [ueq]
  nlinarith only [q3]

#print axioms berKL_thinning_chain
#print axioms berKL_thinning_strict

end Response.Regular.LowDegree