module

public import CriticalQueryActualLateNativeCyclicPGWLocalCost
public import CriticalQueryActualLateNativeCyclicPGWRoom0795
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable FIFO Reference Poissonization
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 3000000 in
theorem native_0795_planted_pgw_base_cost
    (A η ε : ℝ) (hA : 0<A) (hη : 0<η) (hε : 0<ε) :
    ∀ᶠ R : ℝ in atTop,∀ B : ℝ, 0≤B → B≤R^(1/200:ℝ) →
    let T := nativePlantedHorizon0795 A R
    let J := 2*η*R^(-41/200:ℝ)
    (T:ℝ)*nativeCyclicPlantedPgwBase R T B J ≤ ε+512*(A+1)*η^2 := by
  let a := A+1
  let C := (4:ℝ)*(320*a+20736*a^3)
  let D := (4:ℝ)*167936*a^3
  have e1 := native_eventual_power_domination (2*C/ε) (-59/100) 0 (by norm_num)
  have e2 := native_eventual_power_domination (2*D/ε) (-19/25) 0 (by norm_num)
  filter_upwards [native_cyclic_packet_numeric_tails A η hA hη,e1,e2,
    eventually_ge_atTop (1:ℝ)] with R hT e1 e2 hR
  intro B hB hBU
  dsimp only
  let T := nativePlantedHorizon0795 A R
  let J := 2*η*R^(-41/200:ℝ)
  let N := R^2/4
  let q := 4/R
  let d := 2*R
  let u := ((T:ℝ)+q*(T:ℝ)*d)/N
  let b := (T:ℝ)+(T:ℝ)*B
  have hR0 : 0<R := zero_lt_one.trans_le hR
  have hTn : 0≤(T:ℝ) := by positivity
  obtain ⟨_,_,hU,_,_,_,_,_,_⟩ := hT
  have hBase := forest_planted_cost_scale_0795 R a T T T d B N q J hR
     (by unfold a; positivity) hTn hU hTn hU hTn hU (by unfold d; positivity) le_rfl
     hB hBU le_rfl (by unfold q; positivity) le_rfl
  dsimp only at hBase
  change (T:ℝ)*(8*d/N+4*d*(q+u)^2+32*((d*u)^2+(q*b)^2+J^2))≤_ at hBase
  have hC : nativeCyclicPlantedPgwBase R T B J≤
      4*(8*d/N+4*d*(q+u)^2+32*((d*u)^2+(q*b)^2+J^2)) := by
    change 8*d/N+4*d*(q+u)^2+128*((d*u)^2+(q*b)^2+J^2)≤_
    have h1 : 0≤8*d/N := by unfold d N; positivity
    have h2 : 0≤4*d*(q+u)^2 := by unfold d; positivity
    linarith only [h1,h2]
  have hBound := mul_le_mul_of_nonneg_left hBase (show (0:ℝ)≤4 by norm_num)
  have hInv : J*R^(41/200:ℝ)=2*η := by
    unfold J
    rw [mul_assoc,←Real.rpow_add hR0]
    norm_num
  rw [hInv] at hBound
  have h1 : C*R^(-59/100:ℝ)≤ε/2 := by
    rw [Real.rpow_zero] at e1
    have hi := mul_le_mul_of_nonneg_left e1 hε.le
    calc
      _ = ε*(2*C/ε*R^(-59/100:ℝ))/2 := by field_simp;ring
      _ ≤ _ := by linarith only [hi]
  have h2 : D*R^(-19/25:ℝ)≤ε/2 := by
    rw [Real.rpow_zero] at e2
    have hi := mul_le_mul_of_nonneg_left e2 hε.le
    calc
      _ = ε*(2*D/ε*R^(-19/25:ℝ))/2 := by field_simp;ring
      _ ≤ _ := by linarith only [hi]
  change (T:ℝ)*nativeCyclicPlantedPgwBase R T B J≤_
  have hp' : (T:ℝ)*nativeCyclicPlantedPgwBase R T B J≤
      4*((T:ℝ)*(8*d/N+4*d*(q+u)^2+32*((d*u)^2+(q*b)^2+J^2))) :=
    (mul_le_mul_of_nonneg_left hC hTn).trans_eq (by ring)
  unfold C at h1
  unfold D at h2
  nlinarith only [hp',hBound,h1,h2]

set_option maxHeartbeats 2000000 in
theorem native_0795_planted_pgw_perron_costs
    (R T η ν F V : ℝ) (hR : 0<R) (hT : 0<T) (hη : 0≤η)
    (hVU : V≤R^2) (hFU : F≤V*η*R^(-41/100:ℝ))
    (hGap : R^(-41/200:ℝ)/128≤1-ν) :
    let rb := 2*(12288/R^2)/(1-ν)
    2*(4*rb*V/(1-ν)/T) ≤ 3221225472*R^(41/100:ℝ)/T ∧
    8192*(4*rb*F/(1-ν))≤13194139533312*η := by
  let b := 12288/R^2
  let s := R^(-41/200:ℝ)/128
  let rb := 2*b/(1-ν)
  have hs : 0<s := by unfold s; positivity
  have hν : 0<1-ν := hs.trans_le hGap
  have hνs : s^2≤(1-ν)^2 := pow_le_pow_left₀ hs.le hGap 2
  have hss : s^2=(R^(-41/100:ℝ))/(128:ℝ)^2 := by
    unfold s
    rw [div_pow,←Real.rpow_mul_natCast hR.le]
    norm_num
  have hBV : b*V≤12288 := by
    refine (mul_le_mul_of_nonneg_left hVU (show 0≤b by unfold b; positivity)).trans_eq ?_
    unfold b
    field_simp
  have hOne : 16*(b*V)/(1-ν)^2≤3221225472*R^(41/100:ℝ) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hBV (by norm_num)) (sq_nonneg _)).trans ?_
    refine (div_le_div_of_nonneg_left (by norm_num) (by positivity : 0<s^2) hνs).trans_eq ?_
    rw [hss,div_div_eq_mul_div,div_eq_mul_inv,←Real.rpow_neg hR.le]
    norm_num
  have hTwo : 65536*(b*F)/(1-ν)^2≤13194139533312*η := by
    have hf := mul_le_mul_of_nonneg_left hFU (show 0≤b by unfold b; positivity)
    have hf' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBV hη)
      (show 0≤R^(-41/100:ℝ) by positivity)
    have hB : b*F≤12288*η*R^(-41/100:ℝ) :=
      (hf.trans_eq (by ring : b*(V*η*R^(-41/100:ℝ)) = b*V*η*R^(-41/100:ℝ))).trans hf'
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB (by norm_num)) (sq_nonneg _)).trans ?_
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity : 0<s^2) hνs).trans_eq ?_
    rw [hss]
    field_simp
    ring
  dsimp only
  constructor
  · have hh := div_le_div_of_nonneg_right hOne hT.le
    convert hh using 1
    unfold b
    field_simp
    ring
  · convert hTwo using 1
    unfold b
    field_simp
    ring

#print axioms native_0795_planted_pgw_base_cost
#print axioms native_0795_planted_pgw_perron_costs
end
end JSP960.CriticalQuery.FixedSample

