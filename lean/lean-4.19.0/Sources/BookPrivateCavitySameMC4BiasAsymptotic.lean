module

public import BookPrivateCavitySameMC4BiasBound
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Filter
open scoped Topology

theorem c4StaticBias_scaled_bound (d p D V Q R K L η : ℝ)
    (hd : 1≤d) (hD : 1≤D) (hp₀ : 0≤p) (hp₁ : p≤1) (hK : D*p≤K) (hL : 0≤L)
    (hDmax : D≤L*d) (hV₀ : 0≤V) (hVmax : V≤L*d^3)
    (hQ : |Q|≤η*d^4) (hR : |R|≤η*d^5) :
    |c4StaticBias (d^2) p D V Q R|/d^5 ≤
      (L+6)*η+(L*(L+5*K+23)+(K+30)*L^2)/d := by
  have hd₀ : 0<d := by linarith
  have hK₀ : 0≤K := (mul_nonneg (by linarith) hp₀).trans hK
  have hQ' : (D+5)*|Q| ≤ (L+5)*η*d^5 := by
    have hD' : D+5≤(L+5)*d := by nlinarith [hDmax]
    have h := mul_le_mul hD' hQ (abs_nonneg Q) (by positivity)
    nlinarith only [h]
  have hV' : (D+5*K+23)*V ≤ L*(L+5*K+23)*d^4 := by
    have hD' : D+5*K+23≤(L+5*K+23)*d := by nlinarith [mul_nonneg hK₀ (sub_nonneg.mpr hd)]
    have h := mul_le_mul hD' hVmax hV₀ (by positivity)
    nlinarith only [h]
  have hC : d^2*(K+30)*D^2≤(K+30)*L^2*d^4 := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hDmax 2)
      (show 0≤d^2*(K+30) by positivity)
    nlinarith only [h]
  have hb := c4StaticBias_abs_bound (d^2) p D V Q R K (sq_nonneg d) hD hp₀ hp₁ hK hV₀
  apply (div_le_iff₀ (pow_pos hd₀ 5)).mpr
  calc
    _ ≤ ((L+6)*η)*d^5+(L*(L+5*K+23)+(K+30)*L^2)*d^4 := by
      linarith only [hb,hQ',hV',hC,hR]
    _ = _ := by field_simp [hd₀.ne']; ring

theorem c4StaticBias_scaled_tendsto {I : Type*} (l : Filter I)
    (d p D V Q R η : I→ℝ) (K L : ℝ) (hL : 0≤L)
    (hd : Tendsto d l atTop) (hη : Tendsto η l (𝓝 0))
    (h : ∀ᶠ i in l, 1≤D i ∧ 0≤p i ∧ p i≤1 ∧ D i*p i≤K ∧ D i≤L*d i ∧
      0≤V i ∧ V i≤L*(d i)^3 ∧ |Q i|≤η i*(d i)^4 ∧ |R i|≤η i*(d i)^5) :
    Tendsto (fun i => c4StaticBias ((d i)^2) (p i) (D i) (V i) (Q i) (R i)/(d i)^5)
      l (𝓝 0) := by
  have hs : Tendsto (fun i => (L+6)*η i+(L*(L+5*K+23)+(K+30)*L^2)/d i) l (𝓝 0) := by
    simpa using (hη.const_mul (L+6)).add (hd.const_div_atTop _)
  have hh : ∀ᶠ i in l,
      |c4StaticBias ((d i)^2) (p i) (D i) (V i) (Q i) (R i)/(d i)^5| ≤
        (L+6)*η i+(L*(L+5*K+23)+(K+30)*L^2)/d i := by
    filter_upwards [h,hd.eventually_ge_atTop 1] with i hi hdi
    obtain ⟨hiD,hip,hip₁,hiK,himax,hiV,hiVmax,hiQ,hiR⟩ := hi
    rw [abs_div,abs_of_nonneg (pow_nonneg (le_trans zero_le_one hdi) _)]
    exact c4StaticBias_scaled_bound _ _ _ _ _ _ _ _ _ hdi hiD hip hip₁ hiK hL himax hiV hiVmax hiQ hiR
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using hs.neg) hs
  · filter_upwards [hh] with i hi
    exact (abs_le.mp hi).1
  · filter_upwards [hh] with i hi
    exact (abs_le.mp hi).2

end JSP960.BookPrivateCavity.SameM
