module

public import CriticalQueryTrueResidualForestActualOriginalDensityPhysical
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section

theorem forest_original_hole_variance_scale (R k D p E β : ℝ)
    (hR : 1≤R) (hkU : k≤2*R)
    (hD : 0≤D) (hDU : D≤2*R) (hp : 0≤p) (hpU : p≤2/R)
    (hE : 0≤E) (hβ : 0≤β) :
    let W := fun e=>2*(2*(D+1)*e+2*(D+1)+p*(D+1)^2)
    k*((W E)^2/2+(W (D+p*R^2))^2*β)≤
      144*R^3*(E+4)^2+18432*R^5*β := by
  dsimp only
  let W := fun e=>2*(2*(D+1)*e+2*(D+1)+p*(D+1)^2)
  have hRp : 0<R := zero_lt_one.trans_le hR
  have hC : D+1≤3*R := by linarith only [hDU,hR]
  have hC₀ : 0≤D+1 := by linarith only [hD]
  have hWC (e : ℝ) (he : 0≤e) : W e≤12*R*(e+4) := by
    have hP : p*(D+1)^2≤18*R := by
      exact (mul_le_mul hpU (pow_le_pow_left₀ hC₀ hC 2) (sq_nonneg _) (by positivity)).trans_eq
        (by field_simp; ring)
    unfold W
    nlinarith only [hP,hC,mul_le_mul_of_nonneg_right hC he]
  have hPD : D+p*R^2≤4*R := by
    have H := mul_le_mul_of_nonneg_right hpU (sq_nonneg R)
    have h : 2/R*R^2=2*R := by field_simp; ring
    rw [h] at H
    linarith only [H,hDU]
  have hW0 (e : ℝ) (he : 0≤e) : 0≤W e := by unfold W; positivity
  have hW1 := pow_le_pow_left₀ (hW0 E hE) (hWC E hE) 2
  have hWU : W (D+p*R^2)≤96*R^2 := by
    apply (hWC _ (by positivity)).trans
    have H : D+p*R^2+4≤8*R := by linarith only [hPD,hR]
    nlinarith only [mul_le_mul_of_nonneg_left H (show (0:ℝ)≤12*R by positivity)]
  have hW2 := pow_le_pow_left₀ (hW0 (D+p*R^2) (by positivity)) hWU 2
  change k*((W E)^2/2+(W (D+p*R^2))^2*β)≤_
  calc
    _ ≤ (2*R)*((12*R*(E+4))^2/2+(96*R^2)^2*β) :=
      mul_le_mul hkU (add_le_add (div_le_div_of_nonneg_right hW1 (by norm_num))
        (mul_le_mul_of_nonneg_right hW2 hβ)) (by positivity) (by positivity)
    _ = _ := by ring

theorem forest_original_hole_mean_scale (R k D B p d U : ℝ)
    (hR : 4≤R) (hk : 0≤k) (hkU : k≤2*R)
    (hD : 0≤D) (hDU : D≤2*R) (hB : 0≤B)
    (hpU : p≤2/R) (hd : 0≤d) (hdU : d≤2*R)
    (hU : 0≤U) :
    let N := R^2
    let ρ := k/N
    let b := 2*D+2
    let ε := k*(2*(b/(N-k))^2+b*k/(N*(N-k)))+ρ*(B+2)
    p*N+ε*(2*N*d)+(2*ρ+(D+d)*ρ^2)*U≤4500*(B+1)*R^2+20*U/R := by
  dsimp only
  let N := R^2
  let ρ := k/N
  let b := 2*D+2
  let ε := k*(2*(b/(N-k))^2+b*k/(N*(N-k)))+ρ*(B+2)
  have hRp : 0<R := by linarith only [hR]
  have hNN : R^2/2≤N-k := by
    unfold N
    nlinarith only [mul_le_mul_of_nonneg_right hR hRp.le,hkU]
  have hNk : 0<N-k := (by positivity : 0<R^2/2).trans_le hNN
  have hN0 : 0<N := by unfold N; positivity
  have hb : b≤8*R := by unfold b; linarith only [hDU,hR]
  have hb0 : 0≤b := by unfold b; positivity
  have hρ : 0≤ρ := by unfold ρ; positivity
  have hρU : ρ≤2/R := by
    exact (div_le_div_of_nonneg_right hkU hN0.le).trans_eq (by unfold N; field_simp; ring)
  have hbN : b/(N-k)≤16/R := by
    exact ((div_le_div_of_nonneg_right hb hNk.le).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hNN)).trans_eq (by field_simp; ring)
  have hE : ε≤1100*(B+1)/R := by
    have hQ : b*k/(N*(N-k))≤(16/R)*(2/R) := by
      rw [show b*k/(N*(N-k))=(b/(N-k))*ρ by unfold ρ; rw [div_mul_div_comm, mul_comm (N-k) N]]
      exact mul_le_mul hbN hρU hρ (by positivity)
    have hQ2 := pow_le_pow_left₀ (div_nonneg hb0 hNk.le) hbN 2
    have hE1 : k*(2*(b/(N-k))^2+b*k/(N*(N-k)))≤1088/R := by
      refine (mul_le_mul hkU (add_le_add (mul_le_mul_of_nonneg_left hQ2 (by norm_num)) hQ)
        (by positivity) (by positivity)).trans_eq ?_
      field_simp
      ring
    have hE2 := mul_le_mul_of_nonneg_right hρU (show 0≤B+2 by positivity)
    unfold ε
    refine (add_le_add hE1 hE2).trans ?_
    apply (le_div_iff₀ hRp).mpr
    have hId : (1088/R+2/R*(B+2))*R=1088+2*(B+2) := by field_simp
    linarith only [hId,hB]
  have hE0 : 0≤ε := by unfold ε; positivity
  have hE' : ε*(2*N*d)≤4400*(B+1)*R^2 := by
    have hh : 2*N*d≤4*R^3 := (mul_le_mul_of_nonneg_left hdU (by positivity : 0≤2*N)).trans_eq
      (by unfold N; ring)
    exact (mul_le_mul hE hh (by positivity) (by positivity)).trans_eq (by field_simp; ring)
  have hP : p*N≤2*R := (mul_le_mul_of_nonneg_right hpU hN0.le).trans_eq (by unfold N; field_simp; ring)
  have hV : 2*ρ+(D+d)*ρ^2≤20/R := by
    have hDD : D+d≤4*R := by linarith only [hDU,hdU]
    have h0 := pow_le_pow_left₀ hρ hρU 2
    have hSum := add_le_add (mul_le_mul_of_nonneg_left hρU (by norm_num : (0:ℝ)≤2))
      (mul_le_mul hDD h0 (sq_nonneg _) (by positivity : 0≤4*R))
    exact hSum.trans_eq (by field_simp; ring)
  have hVR : (2*ρ+(D+d)*ρ^2)*U≤20*U/R :=
    (mul_le_mul_of_nonneg_right hV hU).trans_eq (by ring)
  have hP' : 2*R≤100*(B+1)*R^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right (show 1≤B+1 by linarith only [hB]) (sq_nonneg R),
      mul_le_mul_of_nonneg_right hR hRp.le]
  change p*N+ε*(2*N*d)+(2*ρ+(D+d)*ρ^2)*U≤_
  exact (add_le_add (add_le_add (hP.trans hP') hE') hVR).trans_eq (by ring)

#print axioms forest_original_hole_variance_scale
#print axioms forest_original_hole_mean_scale
end
end JSP960.CriticalQuery.FixedSample
