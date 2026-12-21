module

public import CriticalQueryActualLateNativeCyclicJanossyWindow0795
public import CriticalQueryActualLateNativeCyclicPacketConditionRates
public import CriticalQueryTrueResidualForestNativeCorePlantedLocalGood
public import CriticalQueryTrueResidualForestNativeCorePlantedNumeric0795
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable FIFO Reference Poissonization
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 2800000 in
theorem native_0795_planted_pgw_room (A e : ℝ) (hA : 0<A) (he : 0<e) :
    ∀ᶠ R : ℝ in atTop, ∀ (V r k : ℕ) (D B μ : ℝ),
    R^2/2≤(V:ℝ) → (V:ℝ)≤R^2 → R/2≤(r:ℝ) → (r:ℝ)≤2*R →
    (k:ℝ)≤R^(21/100:ℝ) → 0≤D → D≤2*R → 0≤B → B≤R^(1/200:ℝ) →
    |((r:ℝ)/V)*D-μ|≤e*R^(-41/200:ℝ) →
    let N := R^2/4
    let T := nativePlantedHorizon0795 A R
    let s := r-k
    let H := V-k
    let q := 4/R
    let q₀ := (s:ℝ)/H
    let qmin := 1/(3*R)
    let J := 2*e*R^(-41/200:ℝ)
    k≤r ∧ k<V ∧ (s:ℝ)<N ∧
    N+2*R+(T:ℝ)*(2*R)≤(H:ℝ) ∧ qmin*(H:ℝ)≤(s:ℝ)-(T:ℝ) ∧
    (k:ℝ)+(T:ℝ)*B≤R/16 ∧ 1/64≤(R/8-((k:ℝ)+(T:ℝ)*B))*qmin ∧
    0≤q₀ ∧ q₀≤q ∧ |q₀*D-μ|≤J := by
  have h1 := native_eventual_power_domination (12*(A+2)) (41/100) 1 (by norm_num)
  have h2 := native_eventual_power_domination (16*(A+2)) (83/200) 1 (by norm_num)
  have h3 := native_eventual_power_domination (16*(A+3)) (141/100) 2 (by norm_num)
  have h4 := native_eventual_power_domination (16/e) (-79/100) (-41/200) (by norm_num)
  filter_upwards [native_cyclic_packet_numeric_tails A e hA he,h1,h2,h3,h4,
    eventually_ge_atTop (32:ℝ)] with R hT h1 h2 h3 h4 hR
  intro V r k D B μ hV hVU hr hrU hk hD hDU hB hBU hμ
  dsimp only
  let L := R^(21/100:ℝ)
  let N := R^2/4
  let T := nativePlantedHorizon0795 A R
  let s := r-k
  let H := V-k
  let q := 4/R
  let q₀ := (s:ℝ)/H
  let qmin := 1/(3*R)
  obtain ⟨hL,_,hTU,_,_,_,_,_,_⟩ := hT
  have hR0 : 0<R := by linarith only [hR]
  have hR1 : 1≤R := by linarith only [hR]
  have hp (x y : ℝ) (h : x≤y) : R^x≤R^y := Real.rpow_le_rpow_of_exponent_le hR1 h
  have hL41 := hp (21/100) (41/100) (by norm_num)
  have hk₁ : k≤r := Nat.cast_le.mp (hk.trans (hL.trans hr))
  have hWide := mul_nonneg (show 0≤R-32 by linarith only [hR]) hR0.le
  have hHalf : R/2<(V:ℝ) := by nlinarith only [hR0,hWide,hV]
  have hk₂ : k<V := Nat.cast_lt.mp (hk.trans_lt (hL.trans_lt hHalf))
  have hs : (s:ℝ)=(r:ℝ)-(k:ℝ) := Nat.cast_sub hk₁
  have hH : (H:ℝ)=(V:ℝ)-(k:ℝ) := Nat.cast_sub hk₂.le
  have hH0 : 0<(H:ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hk₂)
  have hV0 : 0<(V:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hk₂)
  have hR2 : 4*R≤N := by
    unfold N
    nlinarith only [hWide,hR0.le]
  have hsN : (s:ℝ)<N := by linarith only [hs,hrU,hR2,hR0,show (0:ℝ)≤k by positivity]
  have hRoom : N+2*R+(T:ℝ)*(2*R)≤(H:ℝ) := by
    have hTD : (T:ℝ)*(2*R)≤2*(A+1)*R^(141/100:ℝ) := by
      refine (mul_le_mul_of_nonneg_right hTU (by positivity : 0≤2*R)).trans_eq ?_
      calc
        _ = (2*(A+1))*(R^(41/100:ℝ)*R^(1:ℝ)) := by rw [Real.rpow_one]; ring
        _ = _ := by rw [←Real.rpow_add hR0]; norm_num
    have hR' := hp 1 (141/100) (by norm_num)
    rw [Real.rpow_one] at hR'
    have hK' := hk.trans (hp (21/100) (141/100) (by norm_num))
    rw [show R^(2:ℝ)=R^(2:ℕ) from Real.rpow_natCast R 2] at h3
    unfold N
    nlinarith only [hH,hV,hTD,hR',hK',h3,
      mul_nonneg (show 0≤A by linarith) (show 0≤R^(141/100:ℝ) by positivity)]
  have hNeed : (k:ℝ)+(T:ℝ)≤R/6 := by
    rw [Real.rpow_one] at h1
    nlinarith only [hk.trans hL41,hTU,h1,show 0≤R^(41/100:ℝ) by positivity,
      mul_nonneg hA.le (show 0≤R^(41/100:ℝ) by positivity)]
  have hMin : qmin*(H:ℝ)≤(s:ℝ)-(T:ℝ) := by
    have hHV : (H:ℝ)≤R^2 := (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hVU
    have h := mul_le_mul_of_nonneg_left hHV (show 0≤qmin by unfold qmin; positivity)
    have hq : qmin*R^2=R/3 := by unfold qmin; field_simp; ring
    rw [hq] at h
    linarith only [h,hs,hr,hNeed]
  have hBW : (T:ℝ)*B≤(A+1)*R^(83/200:ℝ) := by
    refine (mul_le_mul hTU hBU hB (by positivity : 0≤(A+1)*R^(41/100:ℝ))).trans_eq ?_
    rw [mul_assoc,←Real.rpow_add hR0]
    norm_num
  have hb : (k:ℝ)+(T:ℝ)*B≤R/16 := by
    rw [Real.rpow_one] at h2
    nlinarith only [hk.trans (hp (21/100) (83/200) (by norm_num)),hBW,h2]
  have hfloor : 1/64≤(R/8-((k:ℝ)+(T:ℝ)*B))*qmin := by
    have hh : (R/8-R/16)*qmin=1/48 := by
      unfold qmin
      field_simp
      ring
    exact (show (1:ℝ)/64≤1/48 by norm_num).trans
      (hh ▸ mul_le_mul_of_nonneg_right (sub_le_sub_left hb (R/8))
          (show 0≤qmin by unfold qmin; positivity))
  have hq₀ : q₀≤(r:ℝ)/V := by
    unfold q₀
    rw [hs,hH]
    exact native_planted_quota_rate_not_increased _ _ _ (by positivity) (Nat.cast_lt.mpr hk₂)
      (by nlinarith only [hrU,hV,hWide,hR0])
  have hqU : (r:ℝ)/V≤q := by
    unfold q
    refine (div_le_div_of_nonneg_right hrU hV0.le).trans ?_
    refine (div_le_div_of_nonneg_left (by positivity : 0≤2*R) (by positivity) hV).trans_eq ?_
    field_simp
    ring
  have hHlo : R^2/4≤(H:ℝ) := by
    unfold N at hRoom
    linarith only [hRoom,show 0≤2*R+(T:ℝ)*(2*R) by positivity]
  have hMove : |q₀*D-((r:ℝ)/V)*D|≤e*R^(-41/200:ℝ) := by
    rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_right hq₀ hD))]
    have hId : -(q₀*D-((r:ℝ)/V)*D)=((k:ℝ)/(H:ℝ))*D*(1-(r:ℝ)/V) := by
      unfold q₀
      have hVK : 0<(V:ℝ)-(k:ℝ) := by rw [←hH]; exact hH0
      rw [hs,hH]
      field_simp [hVK.ne',hV0.ne']
      ring
    rw [hId]
    have hTerm : ((k:ℝ)/(H:ℝ))*D≤8*R^(-79/100:ℝ) := by
      have h0 : (k:ℝ)/(H:ℝ)≤R^(21/100:ℝ)/(R^2/4) := by
        exact (div_le_div_of_nonneg_right hk hH0.le).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hHlo)
      refine (mul_le_mul h0 hDU hD (by positivity)).trans_eq ?_
      calc
        _ = 8*(R^(21/100:ℝ)/R^(1:ℝ)) := by rw [Real.rpow_one];field_simp;ring
        _ = _ := by rw [←Real.rpow_sub hR0];norm_num
    refine ((mul_le_mul_of_nonneg_left (sub_le_self 1 (by positivity))
      (show 0≤((k:ℝ)/(H:ℝ))*D by positivity)).trans_eq (mul_one _)).trans (hTerm.trans ?_)
    have hh := mul_le_mul_of_nonneg_left h4 (show 0≤e by positivity)
    have hid : e*(16/e*R^(-79/100:ℝ))=16*R^(-79/100:ℝ) := by field_simp
    rw [hid] at hh
    linarith only [hh,show 0≤R^(-79/100:ℝ) by positivity]
  have hq₀0 : 0≤q₀ := by unfold q₀; positivity
  refine ⟨hk₁,hk₂,hsN,hRoom,hMin,hb,hfloor,hq₀0,hq₀.trans hqU,?_⟩
  have hEq : q₀*D-μ=q₀*D-((r:ℝ)/V)*D+(((r:ℝ)/V)*D-μ) := by ring
  rw [hEq]
  exact (abs_add_le _ _).trans ((add_le_add hMove hμ).trans_eq (by ring))
#print axioms native_0795_planted_pgw_room
end
end JSP960.CriticalQuery.FixedSample

