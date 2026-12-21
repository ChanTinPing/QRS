module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWFailure
public import CriticalQueryActualLateNativeCyclicJanossyWindow0795
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Reference
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 650000 in
theorem native_0795_canonical_pgw_failure_small (A ε : ℝ) (hA : 0<A) (hε : 0<ε)
    (hBig : 8192/A≤ε/2) :
    ∀ᶠ R : ℝ in atTop, ∀ (r L : ℕ) (μ : ℝ) (hμ : 0≤μ),
      R/2≤(r:ℝ)→R^(-41/200:ℝ)/128≤1-μ→
      eventProb (nativeCyclicCanonicalPgwWithFailure r ⌈2*R⌉₊
        (nativePlantedHorizon0795 A R) L μ hμ) (fun x=>x=none)≤ε := by
  have hRoom := native_eventual_power_domination (2*(A+1)) (41/100) 1 (by norm_num)
  have hP1 := native_eventual_power_domination (768/ε) (-159/200) 0 (by norm_num)
  have hP2 := native_eventual_power_domination (384/(A*ε)) (-41/200) 0 (by norm_num)
  have hP4 := native_eventual_power_domination (3*(A+1)/ε) (-59/100) 0 (by norm_num)
  filter_upwards [hRoom,hP1,hP2,hP4,eventually_ge_atTop (1:ℝ)] with R hRoom hP1 hP2 hP4 hR
  intro r L μ hμ hr hG
  let d := R^(-41/200:ℝ)
  let g := 1-μ
  let T := nativePlantedHorizon0795 A R
  let W := ⌈2*R⌉₊
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hd : 0<d := by dsimp [d]; positivity
  have hg : 0<g := (div_pos hd (by norm_num)).trans_le hG
  have hμ1 : μ<1 := by dsimp [g] at hg; linarith
  have hTlo : A*R^(41/100:ℝ)≤(T:ℝ) := Nat.le_ceil _
  have hTpos : 0<(T:ℝ) := lt_of_lt_of_le (by positivity) hTlo
  have hThi : (T:ℝ)≤(A+1)*R^(41/100:ℝ) := by
    have h := Nat.ceil_lt_add_one (show 0≤A*R^(41/100:ℝ) from by positivity)
    change (T:ℝ)<_ at h
    nlinarith only [h,Real.one_le_rpow hR (show (0:ℝ)≤41/100 by norm_num)]
  have hRhi : 2*((A+1)*R^(41/100:ℝ))≤R := by simpa [mul_assoc] using hRoom
  have hTr : T≤r := Nat.cast_le.mp (hThi.trans (by linarith only [hRhi,hr]))
  have hW : 2*R≤(W:ℝ) := Nat.le_ceil _
  have h1 : (1/(2*g))/(r:ℝ)≤128*R^(-159/200:ℝ) := by
    have hlow : d/128*(R/2)≤g*(r:ℝ) := mul_le_mul hG hr (by positivity) hg.le
    calc
      _ ≤ 1/(2*(d/128*(R/2))) := by
        rw [div_div,show 2*g*(r:ℝ)=2*(g*(r:ℝ)) by ring]
        exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hlow (by norm_num))
      _ = _ := by
        unfold d
        have hPow : R^(-41/200:ℝ)*R=R^(159/200:ℝ) := by
          simpa [Real.rpow_one,show (-41/200:ℝ)+1=159/200 by norm_num] using
            (Real.rpow_add hR0 (-41/200:ℝ) 1).symm
        rw [show 2*(R^(-41/200:ℝ)/128*(R/2))=R^(-41/200:ℝ)*R/128 by ring,
          hPow,div_div_eq_mul_div,one_mul,div_eq_mul_inv,←Real.rpow_neg hR0.le]
        ring_nf
  have h2 : (1/(2*g))/(T:ℝ)≤(64/A)*R^(-41/200:ℝ) := by
    have hlow : d/128*(A*R^(41/100:ℝ))≤g*(T:ℝ) := mul_le_mul hG hTlo (by positivity) hg.le
    calc
      _ ≤ 1/(2*(d/128*(A*R^(41/100:ℝ)))) := by
        rw [div_div,show 2*g*(T:ℝ)=2*(g*(T:ℝ)) by ring]
        exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hlow (by norm_num))
      _ = _ := by
        unfold d
        rw [show 2*(R^(-41/200:ℝ)/128*(A*R^(41/100:ℝ)))=A*(R^(-41/200:ℝ)*R^(41/100:ℝ))/64 by ring,
          ←Real.rpow_add hR0,div_div_eq_mul_div,one_mul,div_mul_eq_div_div,div_eq_mul_inv,←Real.rpow_neg hR0.le]
        ring_nf
  have h3 : (1/(2*g))/(g*(T:ℝ))≤8192/A := by
    have hlow : (d/128)^2*(A*R^(41/100:ℝ))≤g^2*(T:ℝ) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hG _) hTlo (by positivity) (by positivity)
    have he : 2*((d/128)^2*(A*R^(41/100:ℝ)))=A/8192 := by
      unfold d
      calc
        _ = A/8192*((R^(-41/200:ℝ)*R^(-41/200:ℝ))*R^(41/100:ℝ)) := by ring
        _ = _ := by rw [←Real.rpow_add hR0,←Real.rpow_add hR0]; norm_num
    rw [div_div,show 2*g*(g*(T:ℝ))=2*(g^2*(T:ℝ)) by ring]
    have h := one_div_le_one_div_of_le (show 0<A/8192 by positivity)
      (show A/8192≤2*(g^2*(T:ℝ)) by rw [←he]; exact mul_le_mul_of_nonneg_left hlow (by norm_num))
    exact h.trans_eq (by field_simp)
  have h4 : (T:ℝ)*(μ/((W:ℝ)+2))≤((A+1)/2)*R^(-59/100:ℝ) := by
    have hq : μ/((W:ℝ)+2)≤1/(2*R) := by
      refine (div_le_div_of_nonneg_right hμ1.le (by positivity)).trans ?_
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    refine (mul_le_mul hThi hq (by positivity) (by positivity)).trans_eq ?_
    rw [show (A+1)*R^(41/100:ℝ)*(1/(2*R)) = ((A+1)/2)*(R^(41/100:ℝ)*R^(-1:ℝ)) by
      rw [Real.rpow_neg_one]; field_simp,←Real.rpow_add hR0]
    norm_num
  have hTiny1 : 128*R^(-159/200:ℝ)≤ε/6 := by
    rw [Real.rpow_zero] at hP1
    have H := (div_le_iff₀ hε).mp (show 768*R^(-159/200:ℝ)/ε≤1 by
      simpa only [div_mul_eq_mul_div] using hP1)
    linarith
  have hTiny2 : (64/A)*R^(-41/200:ℝ)≤ε/6 := by
    rw [Real.rpow_zero] at hP2
    have H := (div_le_iff₀ (show 0<A*ε by positivity)).mp
      (show 384*R^(-41/200:ℝ)/(A*ε)≤1 by simpa only [div_mul_eq_mul_div] using hP2)
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hA).mpr
    nlinarith only [H]
  have hTiny4 : ((A+1)/2)*R^(-59/100:ℝ)≤ε/6 := by
    rw [Real.rpow_zero] at hP4
    have H := (div_le_iff₀ hε).mp
      (show 3*(A+1)*R^(-59/100:ℝ)/ε≤1 by simpa only [div_mul_eq_mul_div] using hP4)
    linarith
  have h := native_cyclic_canonical_pgw_failure r W T L (Nat.cast_pos.mp hTpos) hTr μ hμ hμ1
  change _ ≤ (1/(2*g))/(r:ℝ)+(1/(2*g))/(T:ℝ)+((1/(2*g))/(g*(T:ℝ))+(T:ℝ)*(μ/((W:ℝ)+2))) at h
  exact h.trans (by linarith only [h1,h2,h3,h4,hTiny1,hTiny2,hTiny4,hBig])

#print axioms native_0795_canonical_pgw_failure_small
end
end JSP960.CriticalQuery.FixedSample
