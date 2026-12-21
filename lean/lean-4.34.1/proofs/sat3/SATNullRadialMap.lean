module

public import SATNullRadialVector
@[expose] public section

/-! The two complex insertion maps obey the disk contraction needed for
the radial calculation, including the opposite orientation. -/

noncomputable section
namespace Response.SATSign

def nullRadialMap (a b v : ℝ) (z : ℂ) : ℂ := ((a:ℂ)+(b:ℂ)*z)/(1-(v:ℂ)*z)

private theorem complex_den_norm_pos {v : ℝ} (hv : 0≤v) (hv' : v≤1)
    {z : ℂ} (hz : ‖z‖<1) : 0<‖1-(v:ℂ)*z‖ := by
  apply norm_pos_iff.mpr
  intro he
  have hE : ‖(v:ℂ)*z‖=1 := by
    rw [← (sub_eq_zero.mp he),norm_one]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hv] at hE
  exact (ne_of_lt ((mul_le_of_le_one_left (norm_nonneg z) hv').trans_lt hz)) hE

private theorem norm_div_disk {n d : ℂ} {D : ℝ} (hd : 0<‖d‖) (hgap : ‖n‖^2<‖d‖^2)
    {z : ℂ} (hD : D*(1-‖z‖^2)≤‖d‖^2-‖n‖^2) :
    ‖n/d‖<1 ∧ D/‖d‖^2*(1-‖z‖^2)≤1-‖n/d‖^2 := by
  have hd₂ := sq_pos_of_pos hd
  rw [norm_div]
  refine ⟨(div_lt_one hd).mpr ?_, ?_⟩
  · by_contra! h
    exact not_lt_of_ge (pow_le_pow_left₀ hd.le h 2) hgap
  · rw [div_pow, div_mul_eq_mul_div, one_sub_div hd₂.ne']
    exact div_le_div_of_nonneg_right hD hd₂.le

/-- The aligned map contracts the disk with its exact derivative factor. -/
theorem nullRadialMap_plus {U V : ℝ} (hU : 0≤U) (hU' : U<1) (hV : 0≤V) (hV' : V<1)
    {z : ℂ} (hz : ‖z‖<1) :
    ‖nullRadialMap U (1-U-V) V z‖<1 ∧
      (1-U)*(1-V)/‖1-(V:ℂ)*z‖^2*(1-‖z‖^2)≤1-‖nullRadialMap U (1-U-V) V z‖^2 := by
  let n := (U:ℂ)+((1-U-V:ℝ):ℂ)*z
  let d := 1-(V:ℂ)*z
  have hd : 0<‖d‖ := complex_den_norm_pos hV hV'.le hz
  have hE : ‖d‖^2-‖n‖^2-(1-U)*(1-V)*(1-‖z‖^2)=(1-U)*(U+V)*‖1-z‖^2 := by
    dsimp only [d,n]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hz₂ : 0<1-‖z‖^2 := sub_pos.mpr (pow_lt_one₀ (norm_nonneg z) hz (by decide))
  have hR := mul_nonneg (mul_nonneg (sub_nonneg.mpr hU'.le) (add_nonneg hU hV)) (sq_nonneg ‖1-z‖)
  have hD : (1-U)*(1-V)*(1-‖z‖^2)≤‖d‖^2-‖n‖^2 := by linarith only [hR,hE]
  have hGap : ‖n‖^2<‖d‖^2 := by
    have h := mul_pos (mul_pos (sub_pos.mpr hU') (sub_pos.mpr hV')) hz₂
    linarith only [hD,h]
  exact norm_div_disk hd hGap hD

/-- The opposite map has the distinct derivative factor V(1−V). -/
theorem nullRadialMap_minus {V : ℝ} (hV : 0≤V) (hV' : V<1) {z : ℂ} (hz : ‖z‖<1) :
    ‖nullRadialMap V (-V) V z‖<1 ∧
      V*(1-V)/‖1-(V:ℂ)*z‖^2*(1-‖z‖^2)≤1-‖nullRadialMap V (-V) V z‖^2 := by
  let n := (V:ℂ)+((-V:ℝ):ℂ)*z
  let d := 1-(V:ℂ)*z
  have hd : 0<‖d‖ := complex_den_norm_pos hV hV'.le hz
  have hE : ‖d‖^2-‖n‖^2-V*(1-V)*(1-‖z‖^2)=(1-V)^2+V*(1-V)*‖1-z‖^2 := by
    dsimp only [d,n]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hz₂ : 0≤1-‖z‖^2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg z) hz.le)
  have hR := mul_nonneg (mul_nonneg hV (sub_nonneg.mpr hV'.le)) (sq_nonneg ‖1-z‖)
  have hD : V*(1-V)*(1-‖z‖^2)≤‖d‖^2-‖n‖^2 := by linarith only [hR,hE,sq_nonneg (1-V)]
  have hGap : ‖n‖^2<‖d‖^2 := by
    have h₁ := sq_pos_of_pos (sub_pos.mpr hV')
    have h₂ := mul_nonneg (mul_nonneg hV (sub_nonneg.mpr hV'.le)) hz₂
    linarith only [hR,hE,h₁,h₂]
  exact norm_div_disk hd hGap hD

open Response.SAT (Index)
open Response.Observation (coeff)

def nullRadialTransfer (a b v D : ℝ) (p x : ℂ) (i : Index) : ℂ :=
  ((D:ℂ)^2/((1-(v:ℂ)*p)^3*(1-(v:ℂ)*x)))*
    nullRadialVector (nullRadialMap a b v p) (nullRadialMap a b v x) i

private theorem radialTransfer_norm_le {a b v D : ℝ} (hD : 0≤D) (hv : 0≤v) (hv' : v≤1)
    {p x : ℂ} (hp : ‖p‖<1) (hx : ‖x‖<1)
    (hgp : ‖nullRadialMap a b v p‖<1) (hgx : ‖nullRadialMap a b v x‖<1)
    (hCp : D/‖1-(v:ℂ)*p‖^2*(1-‖p‖^2)≤1-‖nullRadialMap a b v p‖^2)
    (hCx : D/‖1-(v:ℂ)*x‖^2*(1-‖x‖^2)≤1-‖nullRadialMap a b v x‖^2) :
    Summable (fun i : Index=>coeff i.1*‖nullRadialTransfer a b v D p x i‖^2) ∧
      (∑' i : Index, coeff i.1*‖nullRadialTransfer a b v D p x i‖^2)≤
        2/((1-‖p‖^2)^3*(1-‖x‖^2)) := by
  let dp := ‖1-(v:ℂ)*p‖
  let dx := ‖1-(v:ℂ)*x‖
  let up := 1-‖p‖^2
  let ux := 1-‖x‖^2
  let wp := 1-‖nullRadialMap a b v p‖^2
  let wx := 1-‖nullRadialMap a b v x‖^2
  let C := (D:ℂ)^2/((1-(v:ℂ)*p)^3*(1-(v:ℂ)*x))
  have hdp : 0<dp := complex_den_norm_pos hv hv' hp
  have hdx : 0<dx := complex_den_norm_pos hv hv' hx
  have hup : 0<up := sub_pos.mpr (pow_lt_one₀ (norm_nonneg p) hp (by decide))
  have hux : 0<ux := sub_pos.mpr (pow_lt_one₀ (norm_nonneg x) hx (by decide))
  have hwp : 0<wp :=
    sub_pos.mpr (pow_lt_one₀ (norm_nonneg (nullRadialMap a b v p)) hgp (by decide))
  have hwx : 0<wx :=
    sub_pos.mpr (pow_lt_one₀ (norm_nonneg (nullRadialMap a b v x)) hgx (by decide))
  have hp' : (D/dp^2)/wp≤1/up := (div_le_div_iff₀ hwp hup).mpr (by simpa only [one_mul] using hCp)
  have hx' : (D/dx^2)/wx≤1/ux := (div_le_div_iff₀ hwx hux).mpr (by simpa only [one_mul] using hCx)
  have hN : ‖C‖^2=(D/dp^2)^3*(D/dx^2) := by
    unfold C
    rw [norm_div, norm_pow, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hD]
    change (D^2/(dp^3*dx))^2=(D/dp^2)^3*(D/dx^2)
    field_simp [hdp.ne',hdx.ne']
  have hs : HasSum (fun i : Index=>coeff i.1*‖nullRadialTransfer a b v D p x i‖^2)
      (‖C‖^2*(2/(wp^3*wx))) := by
    refine ((nullRadialVector_norm_hasSum hgp hgx).mul_left (‖C‖^2)).congr_fun (fun i => ?_)
    unfold nullRadialTransfer
    rw [norm_mul,mul_pow]
    unfold C
    ring
  refine ⟨hs.summable,?_⟩
  rw [hs.tsum_eq,hN]
  change (D/dp^2)^3*(D/dx^2)*(2/(wp^3*wx))≤2/(up^3*ux)
  calc
    _ = 2*(((D/dp^2)/wp)^3*((D/dx^2)/wx)) := by
      field_simp [hwp.ne',hwx.ne']
    _ ≤ 2*((1/up)^3*(1/ux)) := mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hp' 3) hx' (by positivity) (by positivity)) (by norm_num)
    _ = _ := by field_simp [hup.ne',hux.ne']

/-- The aligned summand in the radial transfer is bounded in the complex
lattice by the original generating vector. -/
theorem nullRadialTransfer_plus_le {U V : ℝ} (hU : 0≤U) (hU' : U<1)
    (hV : 0≤V) (hV' : V<1) {p x : ℂ} (hp : ‖p‖<1) (hx : ‖x‖<1) :
    Summable (fun i : Index=>coeff i.1*‖nullRadialTransfer U (1-U-V) V ((1-U)*(1-V)) p x i‖^2) ∧
      (∑' i : Index, coeff i.1*‖nullRadialTransfer U (1-U-V) V ((1-U)*(1-V)) p x i‖^2)≤
        2/((1-‖p‖^2)^3*(1-‖x‖^2)) := by
  obtain ⟨hgp,hCp⟩ := nullRadialMap_plus hU hU' hV hV' hp
  obtain ⟨hgx,hCx⟩ := nullRadialMap_plus hU hU' hV hV' hx
  exact radialTransfer_norm_le (mul_nonneg (sub_nonneg.mpr hU'.le) (sub_nonneg.mpr hV'.le))
    hV hV'.le hp hx hgp hgx hCp hCx

/-- The opposite summand satisfies the same weighted lattice bound. -/
theorem nullRadialTransfer_minus_le {V : ℝ} (hV : 0≤V) (hV' : V<1)
    {p x : ℂ} (hp : ‖p‖<1) (hx : ‖x‖<1) :
    Summable (fun i : Index=>coeff i.1*‖nullRadialTransfer V (-V) V (V*(1-V)) p x i‖^2) ∧
      (∑' i : Index, coeff i.1*‖nullRadialTransfer V (-V) V (V*(1-V)) p x i‖^2)≤
        2/((1-‖p‖^2)^3*(1-‖x‖^2)) := by
  obtain ⟨hgp,hCp⟩ := nullRadialMap_minus hV hV' hp
  obtain ⟨hgx,hCx⟩ := nullRadialMap_minus hV hV' hx
  exact radialTransfer_norm_le (mul_nonneg hV (sub_nonneg.mpr hV'.le))
    hV hV'.le hp hx hgp hgx hCp hCx

end Response.SATSign
