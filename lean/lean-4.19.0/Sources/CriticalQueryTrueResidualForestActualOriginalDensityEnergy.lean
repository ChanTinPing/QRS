module

public import CriticalQueryTrueResidualForestActualOriginalDensityScales
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section

theorem forest_original_density_source_energy_scale (R p h E β B U K M V W : ℝ)
    (hR : 1≤R) (hp : 1/(2*R)≤p) (hh : R^2/8≤h)
    (hβ : 0≤β) (hK : 0≤K)
    (hM : 0≤M) (hM' : M≤4500*(B+1)*R^2+20*U/R)
    (hV : 0≤V) (hV' : V≤144*R^3*(E+4)^2+18432*R^5*β)
    (hW : 0≤W) (hW' : W≤30*R^2) :
    R*((2*(V+M^2)+2*(1+K*W)^2)/(p*h^2)^2)≤
      10^13*(((E+4)/R)^2+β+(B+1)^2/R+U^2/R^7+(1+K)^2/R) := by
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hp0 : 0<p := (by positivity : 0<1/(2*R)).trans_le hp
  have hh0 : 0<h := (by positivity : 0<R^2/8).trans_le hh
  have hP : R^3/128≤p*h^2 := by
    refine (le_of_eq ?_).trans (mul_le_mul hp (pow_le_pow_left₀
      (by positivity : 0≤R^2/8) hh 2) (sq_nonneg _) hp0.le)
    field_simp
    ring
  have hP' : R^6/16384≤(p*h^2)^2 := by
    refine (le_of_eq ?_).trans (pow_le_pow_left₀ (by positivity : 0≤R^3/128) hP 2)
    ring
  have hW0 : 1+K*W≤31*(1+K)*R^2 := by
    have hhR := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hR 2
    nlinarith only [mul_le_mul_of_nonneg_left hW' hK,hhR,mul_nonneg hK (sq_nonneg R)]
  have hW2 := pow_le_pow_left₀ (by positivity : 0≤1+K*W) hW0 2
  have hM2 := pow_le_pow_left₀ hM hM' 2
  have hSplit (u v : ℝ) : (u+v)^2≤2*u^2+2*v^2 := by nlinarith only [sq_nonneg (u-v)]
  have hM2' := hM2.trans (hSplit (4500*(B+1)*R^2) (20*U/R))
  let Y := 2*(V+M^2)+2*(1+K*W)^2
  have hY : 0≤Y := by unfold Y; positivity
  let S := ((E+4)/R)^2+β+(B+1)^2/R+U^2/R^7+(1+K)^2/R
  have hS : 0≤S := by unfold S; positivity
  have hY' : Y≤R^5*(300*S+36864*S+81000000*S+1600*S+1922*S) := by
    have h1 : (E+4)^2/R^2≤S := by
      unfold S
      rw [div_pow]
      exact le_add_of_nonneg_right (by positivity) |>.trans (le_add_of_nonneg_right (by positivity)) |>.trans
        (le_add_of_nonneg_right (by positivity)) |>.trans (le_add_of_nonneg_right (by positivity))
    have he0 : 0≤((E+4)/R)^2 := sq_nonneg _
    have hb0 : 0≤(B+1)^2/R := div_nonneg (sq_nonneg _) hR0.le
    have hu0 : 0≤U^2/R^7 := div_nonneg (sq_nonneg _) (pow_nonneg hR0.le 7)
    have hk0 : 0≤(1+K)^2/R := div_nonneg (sq_nonneg _) hR0.le
    have h2 : β≤S := by unfold S; linarith only [he0,hb0,hu0,hk0]
    have h3 : (B+1)^2/R≤S := by unfold S; linarith only [he0,hβ,hu0,hk0]
    have h4 : U^2/R^7≤S := by unfold S; linarith only [he0,hβ,hb0,hk0]
    have h5 : (1+K)^2/R≤S := by unfold S; linarith only [he0,hβ,hb0,hu0]
    have h1' := mul_le_mul_of_nonneg_left h1 (show 0≤300*R^5 by positivity)
    have h2' := mul_le_mul_of_nonneg_left h2 (show 0≤36864*R^5 by positivity)
    have h3' := mul_le_mul_of_nonneg_left h3 (show 0≤81000000*R^5 by positivity)
    have h4' := mul_le_mul_of_nonneg_left h4 (show 0≤1600*R^5 by positivity)
    have h5' := mul_le_mul_of_nonneg_left h5 (show 0≤1922*R^5 by positivity)
    have hId1 : 300*R^5*((E+4)^2/R^2)=300*R^3*(E+4)^2 := by field_simp; ring
    have hId3 : 81000000*R^5*((B+1)^2/R)=81000000*(B+1)^2*R^4 := by field_simp; ring
    have hId4 : 1600*R^5*(U^2/R^7)=1600*(U/R)^2 := by field_simp; ring
    have hId5 : 1922*R^5*((1+K)^2/R)=1922*(1+K)^2*R^4 := by field_simp; ring
    rw [hId1] at h1'
    rw [hId3] at h3'
    rw [hId4] at h4'
    rw [hId5] at h5'
    have hSum := add_le_add (add_le_add (add_le_add (add_le_add h1' h2') h3') h4') h5'
    apply le_trans _ (hSum.trans_eq (by ring))
    unfold Y
    calc
      _ ≤ 2*((144*R^3*(E+4)^2+18432*R^5*β)+
          (2*(4500*(B+1)*R^2)^2+2*(20*U/R)^2))+2*(31*(1+K)*R^2)^2 :=
        add_le_add (mul_le_mul_of_nonneg_left (add_le_add hV' hM2') (by norm_num))
          (mul_le_mul_of_nonneg_left hW2 (by norm_num))
      _ = 288*R^3*(E+4)^2+36864*R^5*β+81000000*(B+1)^2*R^4+
           1600*(U/R)^2+1922*(1+K)^2*R^4 := by ring
      _ ≤ _ := by nlinarith only [mul_nonneg (pow_nonneg hR0.le 3) (sq_nonneg (E+4))]
  change R*(Y/(p*h^2)^2)≤10^13*S
  calc
    _ ≤ R*(Y/(R^6/16384)) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hY (by positivity) hP') hR0.le
    _ ≤ R*((R^5*(300*S+36864*S+81000000*S+1600*S+1922*S))/(R^6/16384)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hY' (by positivity)) hR0.le
    _ = 16384*(300*S+36864*S+81000000*S+1600*S+1922*S) := by field_simp; ring
    _ ≤ _ := by linarith only [hS]

#print axioms forest_original_density_source_energy_scale
end
end JSP960.CriticalQuery.FixedSample
