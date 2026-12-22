module

public import CriticalQueryActualLateUniformMarkerBudget
public import CriticalQueryActualLateSurplusPower
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 1800000 in
/-- Direct numerical translation of the finite exact-marked budget.
One subpower quantity H pays all finite-depth factors; no endpoint
geometry estimate is hidden in the asymptotic comparison. -/
theorem exact_marker_budget_scaled_upper (G : SimpleGraph V) [DecidableRel G.Adj]
    (Wh : FixedRawHostWindow G) (K U J s depth radius : ℕ) (q ε β R H : ℝ)
    (hR : 1≤R) (hH : 1≤H) (hq0 : 0≤q) (hε : 0≤ε) (hβ0 : 0≤β)
    (hA : (Wh.cap:ℝ)≤H) (hs : ((s+1:ℕ):ℝ)≤H)
    (hQ : q≤H/R) (hB : β≤H*(U:ℝ)/R)
    (hΓ : frozenLiteralTripleBudget G Wh s≤H/R)
    (hD : 1/(FixedRawHostWindow.mean G)≤H/R)
    (hBD : (Wh.B:ℝ)/(FixedRawHostWindow.mean G)^2≤H/R^2)
    (hB2D : (Wh.B:ℝ)^2/(FixedRawHostWindow.mean G)^2≤H/R^2)
    (hOld : ((Wh.K*Wh.B+Wh.K:ℕ):ℝ)≤H*(K:ℝ))
    (hMean : oneOrdinalScoreFactor s*((∑ v,|degreeReal G v-FixedRawHostWindow.mean G|)/(Fintype.card V:ℝ))≤H*√R)
    (hRate : FixedRawHostWindow.rateBill G Wh (2*s+1) ε≤H*((K:ℝ)+√R)/R^2)
    (hDrop : 4*(Wh.B:ℝ)/(FixedRawHostWindow.mean G)+q≤H/R)
    (hRad : ((Wh.cap*(Wh.cap+2)^radius:ℕ):ℝ)≤H)
    (hDepth : ((Wh.cap*(Wh.cap+2)^depth:ℕ):ℝ)≤H) :
    canonicalFullMarkerBudget G Wh K U J s depth radius q ε β≤
      lateSurplusMacroBudget R K U J (100*H^4) := by
  have hr : 0<R:=lt_of_lt_of_le zero_lt_one hR
  have hp : 0≤H:=zero_le_one.trans hH
  let d := FixedRawHostWindow.mean G
  let m : ℝ := (Wh.cap:ℝ)*U
  let Λ := frozenLiteralTripleBudget G Wh s
  let E := oneOrdinalScoreFactor s*((∑ v,|degreeReal G v-d|)/(Fintype.card V:ℝ))
  let O : ℝ := (Wh.K*Wh.B+Wh.K:ℕ)
  let A := literalMaskNumericalBill K (Wh.cap*U) d Wh.B O Λ E
  let b := FixedRawHostWindow.rateBill G Wh (2*s+1) ε
  change 1/d ≤ H/R at hD
  change (Wh.B:ℝ)/d^2 ≤ H/R^2 at hBD
  change Λ ≤ H/R at hΓ
  have hD0 : 0<d := Wh.mean_pos
  have hm0 : 0≤m := by unfold m; positivity
  have hm : m≤H*U := mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)
  have hΛ0 : 0≤Λ := by unfold Λ frozenLiteralTripleBudget; positivity
  have hE : 0≤E := by unfold E oneOrdinalScoreFactor; positivity
  have ho : 0≤O := by unfold O; positivity
  have hR0 : 0≤√R := Real.sqrt_nonneg R
  have hS : √R/R^2=1/R^(3/2:ℝ) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_two,←Real.rpow_sub hr]
    norm_num
    exact Real.rpow_neg hr.le _
  have hSinv : (R^(3/2:ℝ))⁻¹=√R*(R^2)⁻¹ := by
    simpa only [div_eq_mul_inv,one_mul] using hS.symm
  have hMU (a : ℝ) : a/R^(3/2:ℝ)=a*√R/R^2 := by
    calc
      a/R^(3/2:ℝ)=a*(R^(3/2:ℝ))⁻¹ := div_eq_mul_inv _ _
      _=a*(√R*(R^2)⁻¹) := congrArg (fun v=>a*v) hSinv
      _=a*√R/R^2 := by rw [div_eq_mul_inv,mul_assoc]
  have h1 : (4/d)*((K:ℝ)*Λ)≤4*H^2*(K:ℝ)/R^2 := by
    have h := mul_le_mul hD hΓ hΛ0 (by positivity : 0≤H/R)
    have h' := mul_le_mul_of_nonneg_left h (show 0≤4*(K:ℝ) by positivity)
    convert h' using 1 <;> field_simp
  have h2 : (4*(Wh.B:ℝ)/d^2)*(E+O)≤4*H^2*(√R+K)/R^2 := by
    have hEO : E+O≤H*(√R+K) := by
      rw [mul_add]
      exact add_le_add hMean hOld
    have h := mul_le_mul hBD hEO (add_nonneg hE ho) (by positivity : 0≤H/R^2)
    have h' := mul_le_mul_of_nonneg_left h (show 0≤(4:ℝ) by norm_num)
    convert h' using 1 <;> field_simp
  have h3a : (4/d)*Λ≤4*H^2/R^2 := by
    have h := mul_le_mul hD hΓ hΛ0 (by positivity : 0≤H/R)
    have h' := mul_le_mul_of_nonneg_left h (show 0≤(4:ℝ) by norm_num)
    convert h' using 1 <;> field_simp
  have h3 : (4/d)*Λ+32*(Wh.B:ℝ)^2/d^2≤36*H^2/R^2 := by
    have hh : H≤H^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hH) hp]
    have h := mul_le_mul_of_nonneg_left (hB2D.trans (div_le_div_of_nonneg_right hh (sq_nonneg R))) (show 0≤(32:ℝ) by norm_num)
    have h' := add_le_add h3a h
    convert h' using 1 <;> ring
  have h4 : A≤
      4*H^3*(U:ℝ)*(2*(K:ℝ)+√R)/R^2+90*H^4*(U:ℝ)^2/R^2 := by
    unfold A literalMaskNumericalBill
    push_cast
    change m*((4/d)*((K:ℝ)*Λ)+(4*(Wh.B:ℝ)/d^2)*(E+O))+
      (5/2)*m^2*((4/d)*Λ+32*(Wh.B:ℝ)^2/d^2)≤_
    apply add_le_add
    · have h := mul_le_mul hm (add_le_add h1 h2) (by positivity) (by positivity : 0≤H*(U:ℝ))
      convert h using 1; ring
    · have h := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0 hm 2)
        (show 0≤(5/2:ℝ) by norm_num)) h3 (by positivity) (by positivity : 0≤(5/2:ℝ)*(H*(U:ℝ))^2)
      convert h using 1; ring
  have h5 : m*b≤H^2*(U:ℝ)*((K:ℝ)+√R)/R^2 := by
    have h := mul_le_mul hm hRate (fixed_raw_host_rate_bill_nonneg G Wh (2*s+1) ε hε)
      (by positivity : 0≤H*(U:ℝ))
    convert h using 1; ring
  have h6 : 4*((U*(s+1):ℕ):ℝ)*β^2≤4*H^3*(U:ℝ)^3/R^2 := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left hs (show 0≤4*(U:ℝ) by positivity))
      (pow_le_pow_left₀ hβ0 hB 2) (sq_nonneg _) (by positivity : 0≤4*(U:ℝ)*H)
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h ⊢
    convert h using 1 <;> ring
  have h7 : (3/2)*(m*q)^2≤(3/2)*H^4*(U:ℝ)^2/R^2 := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hm0 hq0)
      (mul_le_mul hm hQ hq0 (by positivity : 0≤H*(U:ℝ))) 2) (show 0≤(3/2:ℝ) by norm_num)
    convert h using 1; ring
  have hd : (4*(Wh.B:ℝ)/d+q)*((K*Wh.cap*(Wh.cap+2)^radius+
      Wh.cap*U*J*(Wh.cap+2)^depth:ℕ):ℝ)≤H^2*((K:ℝ)+(U:ℝ)*J)/R := by
    have h1 : ((K*Wh.cap*(Wh.cap+2)^radius:ℕ):ℝ)≤(K:ℝ)*H := by
      rw [Nat.mul_assoc,Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hRad (Nat.cast_nonneg _)
    have h2 : ((Wh.cap*U*J*(Wh.cap+2)^depth:ℕ):ℝ)≤(U:ℝ)*J*H := by
      rw [show Wh.cap*U*J*(Wh.cap+2)^depth=(U*J)*(Wh.cap*(Wh.cap+2)^depth) by ring,Nat.cast_mul,Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hDepth (by positivity)
    have h := mul_le_mul hDrop (add_le_add h1 h2) (by positivity) (by positivity : 0≤H/R)
    rw [Nat.cast_add]
    convert h using 1; ring
  have hh2 : H^2≤H^4 := by nlinarith [mul_nonneg (sq_nonneg H) (show 0≤H^2-1 by nlinarith)]
  have hh3 : H^3≤H^4 := by nlinarith [mul_nonneg (pow_nonneg hp 3) (sub_nonneg.mpr hH)]
  have h4' : A≤H^4*(8*(K:ℝ)*(U:ℝ)/R^2+4*(U:ℝ)/R^(3/2:ℝ)+90*(U:ℝ)^2/R^2) := by
    apply h4.trans
    have hx := mul_le_mul_of_nonneg_right hh3 (show 0≤4*(U:ℝ)*(2*(K:ℝ)+√R)/R^2 by positivity)
    rw [hMU]
    calc
      _≤H^4*(4*(U:ℝ)*(2*(K:ℝ)+√R)/R^2)+90*H^4*(U:ℝ)^2/R^2 := by
        apply add_le_add_left _ _
        convert hx using 1; ring
      _=_ := by ring
  have h5' : m*b≤H^4*((K:ℝ)*(U:ℝ)/R^2+(U:ℝ)/R^(3/2:ℝ)) := by
    rw [hMU]
    apply h5.trans
    have hx := mul_le_mul_of_nonneg_right hh2 (show 0≤(U:ℝ)*((K:ℝ)+√R)/R^2 by positivity)
    convert hx using 1 <;> ring
  have h6' : 4*((U*(s+1):ℕ):ℝ)*β^2≤H^4*(4*(U:ℝ)^3/R^2) := by
    apply h6.trans
    have hx := mul_le_mul_of_nonneg_right hh3 (show 0≤4*(U:ℝ)^3/R^2 by positivity)
    convert hx using 1; ring
  have hd' : (4*(Wh.B:ℝ)/d+q)*((K*Wh.cap*(Wh.cap+2)^radius+
      Wh.cap*U*J*(Wh.cap+2)^depth:ℕ):ℝ)≤H^4*((K:ℝ)/R+(U:ℝ)*J/R) := by
    apply hd.trans
    have hx := mul_le_mul_of_nonneg_right hh2 (show 0≤((K:ℝ)+(U:ℝ)*J)/R by positivity)
    convert hx using 1 <;> ring
  unfold canonicalFullMarkerBudget
  dsimp only
  change _+(K:ℝ)*(A+(↑(Wh.cap*U:ℕ):ℝ)*b+4*((U*(s+1):ℕ):ℝ)*β^2+(3/2)*((↑(Wh.cap*U:ℕ):ℝ)*q)^2)≤_
  simp only [Nat.cast_mul] at *
  have hTotal := add_le_add hd' (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add h4' h5') h6') h7)
    (Nat.cast_nonneg (α:=ℝ) K))
  apply hTotal.trans
  unfold lateSurplusMacroBudget
  apply sub_nonneg.mp
  convert (show 0≤H^4*(91*((K:ℝ)^2*U/R^2)+96*((K:ℝ)*(U:ℝ)^3/R^2)+
     95*((K:ℝ)*(U:ℝ)/R^(3/2:ℝ))+(17/2)*((K:ℝ)*(U:ℝ)^2/R^2)+
     99*((K:ℝ)/R)+99*((J:ℝ)*(U:ℝ)/R)) by positivity) using 1; ring

#print axioms exact_marker_budget_scaled_upper
end
end JSP960.CriticalQuery.FixedSample

