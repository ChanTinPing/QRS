module

public import Response.SATSign.FaceCertificate
@[expose] public section

namespace Response.SATSign
open Set Finset



theorem schurFeeAt_sound {E b η n m D : ℤ}
    (hE : 0<E) (hη : 0<η) (hn : 0<n) (hm : 0≤m) (hD : 0<D) :
    (schurFeeAt E b η n m D : ℝ)*((η:ℝ)/E)/(D:ℝ) ≤
      lossPrice ((b:ℝ)/E) ((n:ℝ)/E) ((m:ℝ)/E) := by
  have ha := floor_le_div (D*E*((2*E-3*b)*m+(E-3*b)*n))
    (show 0<3*η*(m+n)^2 by positivity)
  unfold schurFeeAt
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (by positivity)).trans ?_
  unfold lossPrice
  push_cast
  have hEr : (E:ℝ)≠0 := by positivity
  have hηr : (η:ℝ)≠0 := by positivity
  have hDr : (D:ℝ)≠0 := by positivity
  have hmn : (m:ℝ)+(n:ℝ)≠0 := by positivity
  apply le_of_eq
  field_simp

theorem gridNullFee_sound {E b η n u X Q D : ℤ}
    (hE : 0<E) (hη : 0<η) (hn : 0<n) (hu : 0≤u) (hX : 0<X)
    (hQ : 0<Q) (hD : 0<D) (hscale : X*Q=E^2) :
    (gridNullFee E b η n u Q D : ℝ)*((η:ℝ)/E)/(D:ℝ) ≤ min
      (lossPrice ((b:ℝ)/E) ((n:ℝ)/E) ((n:ℝ)/E))
      (lossPrice ((b:ℝ)/E) ((n:ℝ)/E) (Real.sqrt (((n:ℝ)/E)^2+(u:ℝ)/X))) := by
  let m := gridCenterRoot n u Q+1
  have hm : 0≤m := by unfold m gridCenterRoot floorSqrtInt; positivity
  have hEr : 0<(E:ℝ) := by positivity
  have hXr : 0<(X:ℝ) := by positivity
  have hnR : 0<(n:ℝ)/E := by positivity
  have huR : 0≤(u:ℝ)/X := by positivity
  have hs : Real.sqrt (((n:ℝ)/E)^2+(u:ℝ)/X)≤(m:ℝ)/E := by
    apply (le_div_iff₀ hEr).2
    have hh := (floorSqrtInt_bounds (show 0≤n^2+u*Q by positivity)).2
    change Real.sqrt (((n:ℝ)/E)^2+(u:ℝ)/X)*(E:ℝ)≤(m:ℝ)
    have hs₁ : (((n:ℝ)/E)^2+(u:ℝ)/X)*(E:ℝ)^2=(n:ℝ)^2 + (u:ℝ)*(Q:ℝ) := by
      have h : (X:ℝ)*(Q:ℝ)=(E:ℝ)^2 := by exact_mod_cast hscale
      calc
        _ = (n:ℝ)^2+((u:ℝ)/X)*(E:ℝ)^2 := by field_simp [hEr.ne']
        _ = _ := by rw [← h]; field_simp [hXr.ne']
    calc
      _ = Real.sqrt (((n:ℝ)/E)^2+(u:ℝ)/X) * Real.sqrt ((E:ℝ)^2) := by rw [Real.sqrt_sq hEr.le]
      _ = Real.sqrt ((((n:ℝ)/E)^2+(u:ℝ)/X)*(E:ℝ)^2) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt ((n:ℝ)^2 + (u:ℝ)*(Q:ℝ)) := by rw [hs₁]
      _ ≤ _ := by simpa [m,gridCenterRoot] using hh
  have hs' : ((n:ℝ)/E)≤Real.sqrt (((n:ℝ)/E)^2+(u:ℝ)/X) :=
    (Real.le_sqrt hnR.le (by positivity)).2 (le_add_of_nonneg_right huR)
  have h1 : gridNullFee E b η n u Q D≤schurFeeAt E b η n n D := min_le_left _ _
  have h2 : gridNullFee E b η n u Q D≤schurFeeAt E b η n m D := min_le_right _ _
  have f (z : ℤ) (h : gridNullFee E b η n u Q D≤schurFeeAt E b η n z D) (hz : 0≤z) :
      (gridNullFee E b η n u Q D : ℝ)*((η:ℝ)/E)/(D:ℝ) ≤
      lossPrice ((b:ℝ)/E) ((n:ℝ)/E) ((z:ℝ)/E) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)) (by positivity)).trans
      (schurFeeAt_sound hE hη hn hz hD)
  have hleft := f n h1 hn.le
  have hright := f m h2 hm
  refine le_min hleft ((le_min hleft hright).trans (lossPrice_endpoint_min hnR.le (by positivity) hs' hs))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The rounded integer row test is the only condition on the positive
witness. The search for such a witness is not trusted. -/
theorem gridSchurWitness {E Z η D R H : ℤ} (J : ι → ι → ℤ) (n W u v : ι → ℤ) (b Q : ℤ)
    (hE : 0<E) (hZ : 0<Z) (hη : 0<η) (hD : 0<D) (hR : 0<R)
    (hW : ∀ i,0<W i) (hv : ∀ i,0<v i)
    (hrow : ∀ i,intReply J v i * W i * D * R ≤ H * (v i) * (gridNullFee E b η (n i) (u i) Q D) * Z) :
    ∀ i,rowResponse (realFaceMatrix E Z η J) (fun i=>(v i:ℝ)) i ≤
      ((H:ℝ)/R)*((gridNullFee E b η (n i) (u i) Q D:ℝ)*((η:ℝ)/E)/D/(W i))*((v i:ℝ)) := by
  intro i
  let p := gridNullFee E b η (n i) (u i) Q D
  have ha : (0:ℝ)<(E:ℝ) := by positivity
  have hz : (0:ℝ)<(Z:ℝ) := by positivity
  have hd : (0:ℝ)<(D:ℝ) := by positivity
  have hr : (0:ℝ)<(R:ℝ) := by positivity
  have hw : (0:ℝ)<(W i:ℝ) := by exact_mod_cast hW i
  have hηr : (0:ℝ)<(η:ℝ) := by positivity
  have heq : (fun j=>(v j:ℝ))=boxToReal 1 v := by ext; simp [boxToReal]
  rw [heq,intReply_toReal J v i hE (by norm_num) hZ]
  simp only [Int.cast_one,mul_one]
  change (η:ℝ)/(E*Z)*(intReply J v i:ℝ) ≤
      (H:ℝ)/R*((p:ℝ)*((η:ℝ)/E)/D/(W i))*(v i:ℝ)
  have hh : (intReply J v i:ℝ)*(W i:ℝ)*(D:ℝ)*(R:ℝ)≤
      (H:ℝ)*(v i:ℝ)*(p:ℝ)*(Z:ℝ) := by exact_mod_cast hrow i
  field_simp [ha.ne',hz.ne',hd.ne',hr.ne',hw.ne']
  nlinarith only [hh]

end Response.SATSign
