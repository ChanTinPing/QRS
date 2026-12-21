module

public import Response.SATSign.FaceRadical
public import Response.SATSign.FaceIntegerKernel
@[expose] public section

namespace Response.SATSign


/-- Python's isqrt and the next integer give outward bounds. -/
theorem floorSqrtInt_bounds {x : ℤ} (hx : 0≤x) :
    (floorSqrtInt x : ℝ) ≤ Real.sqrt (x : ℝ) ∧
      Real.sqrt (x : ℝ) ≤ (floorSqrtInt x : ℝ)+1 := by
  have hxr : (0:ℝ)≤(x:ℝ) := by exact_mod_cast hx
  have hlo : floorSqrtInt x ^2≤x := by
    unfold floorSqrtInt
    have h := Nat.sqrt_le x.toNat
    rw [← pow_two] at h
    exact_mod_cast (show (((Nat.sqrt x.toNat)^2 : ℕ) : ℤ)≤x by
      rw [← Int.toNat_of_nonneg hx]
      exact_mod_cast h)
  have hhi : x < (floorSqrtInt x+1)^2 := by
    unfold floorSqrtInt
    have h := Nat.lt_succ_sqrt x.toNat
    rw [← pow_two] at h
    exact_mod_cast (show x<(((Nat.sqrt x.toNat+1)^2 : ℕ) : ℤ) by
      rw [← Int.toNat_of_nonneg hx]
      exact_mod_cast h)
  have hs : 0≤floorSqrtInt x := by unfold floorSqrtInt; positivity
  exact ⟨(Real.le_sqrt (by exact_mod_cast hs) hxr).2 (by exact_mod_cast hlo),
    (Real.sqrt_le_left (by exact_mod_cast (show 0≤floorSqrtInt x+1 by omega))).2
       (by exact_mod_cast hhi.le)⟩

/-- C in its original units, d the integer linear denominator, e the
integer discriminant fee, n the shift and Q the final squared rescale. -/

theorem radicalGrid_sound {d e n Q : ℤ} {C : Box} {c : ℝ}
    (hd : 0<d) (hQ : 0<Q) (hCl : 0≤C.lo)
    (hdisc : 0≤C.lo^2-e) (hc : C.Holds 1 c) :
    (radicalGrid d e n Q C).Holds 1
      ((((c+Real.sqrt (c^2-(e:ℝ)))/(d:ℝ))^2-(n:ℝ)^2)/(Q:ℝ)) := by
  have hc₁ : (C.lo:ℝ)≤c := by simpa [Box.Holds] using hc.1
  have hc₂ : c≤(C.hi:ℝ) := by simpa [Box.Holds] using hc.2
  have hc₀ : 0≤c := (by exact_mod_cast hCl : (0:ℝ)≤(C.lo:ℝ)).trans hc₁
  have hs₁ := pow_le_pow_left₀ (by exact_mod_cast hCl : (0:ℝ)≤(C.lo:ℝ)) hc₁ 2
  have hs₂ := pow_le_pow_left₀ hc₀ hc₂ 2
  have hs₂' : 0≤C.hi^2-e := by
    have hx : (0:ℝ)≤(C.lo:ℝ)^2-(e:ℝ) := by exact_mod_cast hdisc
    exact_mod_cast (show 0≤(C.hi:ℝ)^2-(e:ℝ) by linarith)
  have hr₁ := (floorSqrtInt_bounds hdisc).1.trans (Real.sqrt_le_sqrt (by push_cast; exact sub_le_sub_right hs₁ (e:ℝ)))
  have hr₂ := (Real.sqrt_le_sqrt (by push_cast; exact sub_le_sub_right hs₂ (e:ℝ))).trans (floorSqrtInt_bounds hs₂').2
  let l := (C.lo + floorSqrtInt (C.lo^2-e)) / d
  let u := ceilDiv (C.hi + floorSqrtInt (C.hi^2-e)+1) d
  let m := (c+Real.sqrt (c^2-(e:ℝ)))/(d:ℝ)
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have hQR : 0<(Q:ℝ) := by exact_mod_cast hQ
  have hL : (l:ℝ)≤m :=
    (floor_le_div _ hd).trans (div_le_div_of_nonneg_right (by push_cast at hr₁ ⊢; linarith) hdR.le)
  have hU : m≤(u:ℝ) :=
    (div_le_div_of_nonneg_right (by push_cast at hr₂ ⊢; linarith) hdR.le).trans (div_le_ceil _ hd)
  have hl₀ : 0≤l := by
    unfold l floorSqrtInt
    exact Int.ediv_nonneg (add_nonneg hCl (by positivity)) hd.le
  have hls := pow_le_pow_left₀ (by exact_mod_cast hl₀ : (0:ℝ)≤(l:ℝ)) hL 2
  have hus := pow_le_pow_left₀ ((by exact_mod_cast hl₀ : (0:ℝ)≤(l:ℝ)).trans hL) hU 2
  change ((((l*l-n*n)/Q : ℤ):ℝ) ≤ ((1:ℤ):ℝ)*((m^2-(n:ℝ)^2)/(Q:ℝ))) ∧
    ((1:ℤ):ℝ)*((m^2-(n:ℝ)^2)/(Q:ℝ)) ≤ ((ceilDiv (u*u-n*n) Q:ℤ):ℝ)
  simp only [Int.cast_one,one_mul]
  constructor
  · exact (floor_le_div _ hQ).trans (div_le_div_of_nonneg_right (by push_cast; nlinarith only [hls]) hQR.le)
  · exact (div_le_div_of_nonneg_right (by push_cast; nlinarith only [hus]) hQR.le).trans (div_le_ceil _ hQ)

/-- Both certificates use integer scales E, X and Q with X Q = E².
C encloses (E-b)n + E²r in literal integer units. -/
theorem lossInverse_grid {E X Q b n : ℤ} {r : ℝ} {C : Box}
    (hE : 0<E) (hX : 0<X) (hQ : 0<Q) (hscale : X*Q=E^2)
    (hb : 0≤b) (hb' : 2*b<E) (hCl : 0≤C.lo)
    (hdisc : 0≤C.lo^2-b*(2*E-3*b)*n^2)
    (hc : C.Holds 1 (((E-b)*n : ℤ)+(E:ℝ)^2*r)) :
    (radicalGrid (2*E-3*b) (b*(2*E-3*b)*n^2) n Q C).Holds X
      (lossInverse ((b:ℝ)/E) ((n:ℝ)/E) r) := by
  have hEr : 0<(E:ℝ) := by exact_mod_cast hE
  have hXr : 0<(X:ℝ) := by exact_mod_cast hX
  have hQr : 0<(Q:ℝ) := by exact_mod_cast hQ
  have hsr : (X:ℝ)*(Q:ℝ)=(E:ℝ)^2 := by exact_mod_cast hscale
  have hd : 0<2*E-3*b := by linarith only [hb,hb']
  have hrd : ((2*E-3*b : ℤ):ℝ)=(E:ℝ)*(2-3*((b:ℝ)/E)) := by
    push_cast
    field_simp [hEr.ne']
  let C₀ : ℝ := (1-(b:ℝ)/E)*((n:ℝ)/E)+r
  let R₀ : ℝ := C₀^2-((b:ℝ)/E)*(2-3*((b:ℝ)/E))*((n:ℝ)/E)^2
  let c : ℝ := (((E-b)*n : ℤ):ℝ)+(E:ℝ)^2*r
  let e : ℤ := b*(2*E-3*b)*n^2
  let d : ℤ := 2*E-3*b
  have hCc : c=(E:ℝ)^2*C₀ := by
    unfold c C₀
    push_cast
    field_simp [hEr.ne']
  have hee : c^2-(e:ℝ)=(E:ℝ)^4*R₀ := by
    rw [hCc]
    unfold R₀ e
    push_cast
    field_simp [hEr.ne']
  have hM :
      (c+Real.sqrt (c^2-(e:ℝ)))/(d:ℝ) =
        (E:ℝ)*((C₀+Real.sqrt R₀)/(2-3*((b:ℝ)/E))) := by
    change (c+Real.sqrt (c^2-(e:ℝ)))/(((2*E-3*b:ℤ):ℝ)) = _
    rw [hee,hCc,Real.sqrt_mul (by positivity : 0≤(E:ℝ)^4),
      show (E:ℝ)^4=((E:ℝ)^2)^2 by ring,Real.sqrt_sq (by positivity),hrd]
    have hp : 0<2-3*((b:ℝ)/E) := by
      have hz : 0<((2*E-3*b:ℤ):ℝ) := by exact_mod_cast hd
      rw [hrd] at hz
      exact pos_of_mul_pos_right hz hEr.le
    field_simp
  have hnorm :
      ((((c+Real.sqrt (c^2-(e:ℝ)))/(d:ℝ))^2-(n:ℝ)^2)/(Q:ℝ)) =
      (X:ℝ)*lossInverse ((b:ℝ)/E) ((n:ℝ)/E) r := by
    rw [hM]
    unfold lossInverse
    change _ = (X:ℝ)*(((C₀+Real.sqrt R₀)/(2-3*((b:ℝ)/E)))^2-((n:ℝ)/E)^2)
    apply (div_eq_iff hQr.ne').2
    rw [show ∀ x : ℝ, (X:ℝ)*x*(Q:ℝ) = ((X:ℝ)*(Q:ℝ))*x by intro; ring,hsr]
    field_simp [hEr.ne']
  have H := radicalGrid_sound (d:=d) (e:=e) (c:=c) (n:=n) hd hQ hCl hdisc hc
  rw [hnorm] at H
  simpa [Box.Holds] using H

/-- The floor/ceil step creating C from one rational reply. -/

theorem replyIntercept_sound {E b n p v Q : ℤ} (hQ : 0<Q) :
    (replyIntercept E b n p v Q).Holds 1
      (((E-b)*n : ℤ)+((p*v : ℤ):ℝ)/(Q:ℝ)) := by
  have l := floor_le_div (p*v) hQ
  have u := div_le_ceil (p*v) hQ
  unfold replyIntercept Box.Holds
  simp only [Int.cast_add,Int.cast_one,one_mul]
  exact ⟨add_le_add_right l _,add_le_add_right u _⟩

end Response.SATSign

