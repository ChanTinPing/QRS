module

public import BookPrivateCavitySameMStaticTrueDegreeAuxCut
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
noncomputable section

/-- A polynomial budget for cut-relative errors; x is an arbitrarily
small positive power of N, larger than both log N and the motif size. -/
theorem aux_poly_numeric {x r L m δ w : ℝ}
    (hx : 100≤x) (hr : 0≤r) (hrx : r≤x) (hLx : L≤x)
    (hm : 0<m) (hinv : 1/m≤1/x^6)
    (hd : 0≤δ) (hdx : δ≤1/x^6) (hw : 0≤w) (hwx : w≤1/x^6) :
    let eps:=2*δ+r*w
    let beta:=r*(1+8*(δ+1/m))
    let b:=3*beta/m
    let err:=L*(2*r*(8*(δ+1/m)+b)+r*(eps+3/m))
    r+3≤m ∧ 4≤m ∧ δ≤1/2 ∧ eps≤1 ∧ b≤1/2 ∧ err≤1/x := by
  intro eps beta b err
  have hx0 : 0<x := by linarith
  have hx1 : 1≤x := by linarith
  have hx6 : 0<x^6 := by positivity
  have hpow : x^5≤x^6 := by
    have h := mul_nonneg (pow_nonneg hx0.le 5) (show 0≤x-1 by linarith)
    nlinarith only [h]
  have hinv65 : 1/x^6≤1/x^5 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
  have hpow5 : 100≤x^5 := by
    have h : x^1≤x^5 := pow_le_pow_right₀ hx1 (by norm_num)
    rw [pow_one] at h
    exact hx.trans h
  have hsm : 1/x^5≤1/100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpow5
  have hδsmall := hdx.trans (hinv65.trans hsm)
  have hmsmall := hinv.trans (hinv65.trans hsm)
  have hmbig : x^6≤m := by
    have h := (div_le_div_iff₀ hm hx6).mp hinv
    simpa using h

  have hbetal : beta≤2*r := by
    dsimp [beta]
    have h : 1+8*(δ+1/m)≤2 := by linarith only [hδsmall,hmsmall]
    rw [mul_comm 2 r]
    exact mul_le_mul_of_nonneg_left h hr
  have hxe : x*(1/x^6)=1/x^5 := by field_simp [hx0.ne']; ring
  have hb : b≤6*(1/x^5) := by
    dsimp [b]
    calc
      3*beta/m = 3*beta*(1/m) := by ring
      _ ≤ 3*(2*x)*(1/x^6) := by
        have h : beta≤2*x := hbetal.trans (by linarith only [hrx])
        gcongr
      _ = _ := by rw [←hxe]; ring
  have heps : eps≤3*(1/x^5) := by
    dsimp [eps]
    have h : r*w≤x*(1/x^6) := by gcongr
    rw [hxe] at h
    linarith only [h,hdx.trans hinv65]
  have hlm : 3/m≤3*(1/x^5) := by
    rw [show 3/m=3*(1/m) by ring]
    exact mul_le_mul_of_nonneg_left (hinv.trans hinv65) (by norm_num)
  have hLr : L*r≤x*x := mul_le_mul hLx hrx hr hx0.le
  have hs : 0≤2*(8*(δ+1/m)+b)+(eps+3/m) := by
    dsimp [b,eps]
    positivity
  have hu : 2*(8*(δ+1/m)+b)+(eps+3/m)≤50*(1/x^5) := by
    linarith only [hdx.trans hinv65,hinv.trans hinv65,hb,heps,hlm]
  have hfinal : err≤1/x := by
    have heq : err=(L*r)*(2*(8*(δ+1/m)+b)+(eps+3/m)) := by dsimp [err]; ring
    rw [heq]
    calc
      _ ≤ (x*x)*(50*(1/x^5)) := mul_le_mul hLr hu hs (by positivity)
      _ = 50/x^3 := by field_simp [hx0.ne']; ring
      _ ≤ 1/x := by
        apply (div_le_div_iff₀ (by positivity : 0<x^3) hx0).mpr
        have hu := mul_nonneg hx0.le (show 0≤x^2-50 by nlinarith)
        nlinarith only [hu]
  have hxpow : x+3≤x^6 := by
    have h₁ : x^2≤x^6 := pow_le_pow_right₀ hx1 (by norm_num)
    nlinarith only [h₁,mul_nonneg hx0.le (show 0≤x-2 by linarith),hx]
  exact ⟨(by linarith : r+3≤x+3).trans (hxpow.trans hmbig),by linarith,
    by linarith, heps.trans ((mul_le_mul_of_nonneg_left hsm (by norm_num : (0:ℝ)≤3)).trans (by norm_num)),
    hb.trans ((mul_le_mul_of_nonneg_left hsm (by norm_num : (0:ℝ)≤6)).trans (by norm_num)),hfinal⟩
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
