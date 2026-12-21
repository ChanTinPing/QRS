module

public import TrueFourCyclePhysicalC4Profile
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalInvariants
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open scoped BigOperators Classical
noncomputable section

theorem physical_C4_raw_transport_coefficient {S h : ℝ} (hS : 1≤S) (hh : 1≤h) :
    twoSideTransportCoefficient 6 3 (60*S) 72 (10*S) (12*S) (2*h)≤30000*h*S := by
  have h₀ : S≤h*S := by simpa using mul_le_mul_of_nonneg_right hh (zero_le_one.trans hS)
  have h₁ : 1≤h*S := hS.trans h₀
  have h₂ : h≤h*S := by simpa using mul_le_mul_of_nonneg_left hS (zero_le_one.trans hh)
  unfold twoSideTransportCoefficient
  linarith only [h₀,h₁,h₂]

theorem physical_C4_private_transport_coefficient {S h d u C : ℝ}
    (hS : 1≤S) (hh : 1≤h) (hd0 : 0≤d) (hd1 : d≤1)
    (hu0 : 0≤u) (hu : u≤d) (huD : h*u^2≤d) (hC : 0≤C) :
    twoSideTransportCoefficient (6*d) u (60*S*d) C (10*S) (12*S) (2*h)≤
      12000*S*(d+C) := by
  have hS0 := zero_le_one.trans hS
  have hDu : d*u≤d := mul_le_of_le_one_right hd0 (hu.trans hd1)
  have hD₂ : d^2≤d := by rw [pow_two]; exact mul_le_of_le_one_right hd0 hd1
  have hD₃ : d^3≤d := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (sq_nonneg d) hd1).trans hD₂
  have hU₂ : u^2≤d := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hh (sq_nonneg u)).trans huD
  have hS₂ : S*d^2≤S*d := mul_le_mul_of_nonneg_left hD₂ hS0
  have hSu : S*(d*u)≤S*d := mul_le_mul_of_nonneg_left hDu hS0
  have hSU₂ : S*u^2≤S*d := mul_le_mul_of_nonneg_left hU₂ hS0
  have hSUD₂ : S*(h*u^2)≤S*d := mul_le_mul_of_nonneg_left huD hS0
  have hT : 12*d+u≤13*d := by linarith only [hu]
  have hW : 2*(60*S*d)+(12*d+u)*(12*S)≤276*S*d := by
    have H := mul_le_mul_of_nonneg_right hT (show 0≤12*S by positivity)
    linarith only [H]
  have hRepeat := mul_le_mul hW hT (show 0≤12*d+u by positivity)
    (show 0≤276*S*d by positivity)
  have hMax : 6*d+u≤7*d := by linarith only [hu]
  have hCube := pow_le_pow_left₀ (show 0≤6*d+u by positivity) hMax (3:ℕ)
  have hSd : d≤S*d := by simpa using mul_le_mul_of_nonneg_right hS hd0
  have hCS : 0≤C*S := mul_nonneg hC hS0
  unfold twoSideTransportCoefficient
  have hSD : 0≤S*d := mul_nonneg hS0 hd0
  linear_combination 8616*hS₂ + 480*hSu + 36*hSU₂ + 72*hSUD₂ + 2*hRepeat +
    4*hCube + 1372*hD₃ + 1372*hSd + 11864*hCS + 1424*hSD

/-- Both terminal marginal changes on the same physical edge catalogue.
Only the second uses a signed Gram and the small pointwise difference. -/
theorem physical_C4_two_leg_price
    (n : ℕ) (g : Graph) (r x m : CutEdge g→ℝ) {p h q C : ℝ}
    (hn : 1≤n) (hp : 0<p) (hp1 : p≤1) (hh : 1≤h) (hScale : h=(n:ℝ)*p^2)
    (hq : 0≤q) (hq' : q≤4/Real.sqrt n) (hC : 0≤C)
    (hr : ∀ e,r e∈Set.Icc (0:ℝ) 1)
    (hx : ∀ e,x e∈Set.Icc (0:ℝ) (2/Real.sqrt h))
    (hm : ∀ e,m e∈Set.Icc (0:ℝ) (2/Real.sqrt h))
    (hDiff : ∀ e, |x e-m e|≤h^(-3/4:ℝ))
    (hrRow : ∀ u : Fin n,(∑ v,twoSidePhysicalMatrix n g r u v)≤6*Real.sqrt n)
    (hRow : ∀ u : Fin n,(∑ v,prefixAdjacency g u v)≤3*(n:ℝ)*p)
    (hCode : ∀ u v : Fin n,u≠v → signedSquare (prefixAdjacency g) u v≤2*h)
    (hGram : ∀ u v : Fin n,u≠v →
      let M : Matrix (Fin n) (Fin n) ℝ := signedCenter (twoSidePhysicalMatrix n g m) q
      |(M^2) u v|≤C) :
    let A := fun f => signedC4 (signedCenter (twoSidePhysicalMatrix n g f) q)
    8*|A r-A m|≤
      60000*h*Real.sqrt n*(∑ e,|r e-x e|)+
      24000*Real.sqrt n*(1/Real.sqrt h+C)*(∑ e,|x e-m e|) := by
  intro A
  let S := Real.sqrt (n:ℝ)
  let H := Real.sqrt h
  let d := 1/H
  let u := h^(-3/4:ℝ)
  have hS : 1≤S := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hS0 := zero_le_one.trans hS
  have hH : 1≤H := Real.one_le_sqrt.mpr hh
  have hh0 : 0<h := zero_lt_one.trans_le hh
  have hH0 : 0<H := zero_lt_one.trans_le hH
  have hd0 : 0≤d := by unfold d; positivity
  have hd : d≤1 := div_le_self (by norm_num) hH
  have hdu : d=h^(-1/2:ℝ) := by
    unfold d H
    rw [Real.sqrt_eq_rpow,show (-1/2:ℝ)=-(1/2) by ring,Real.rpow_neg hh0.le,one_div]
  have hu0 : 0≤u := Real.rpow_nonneg hh0.le _
  have hud : u≤d := by
    rw [hdu]
    exact Real.rpow_le_rpow_of_exponent_le hh (by norm_num)
  have huD : h*u^2≤d := by
    rw [hdu]
    apply le_of_eq
    calc
      _ = h^(1:ℝ)*((h^(-3/4:ℝ))*(h^(-3/4:ℝ))) := by rw [Real.rpow_one,pow_two]
      _ = h^(-1/2:ℝ) := by rw [←Real.rpow_add hh0,←Real.rpow_add hh0]; norm_num
  obtain ⟨hxRow,hxMax,hxMass,hxDiag,hxGram⟩ :=
    physical_c4_weighted_profile n g x hn hp hp1 hh hScale hq hq' hx hRow hCode
  obtain ⟨hmRow,hmMax,hmMass,hmDiag,_⟩ :=
    physical_c4_weighted_profile n g m hn hp hp1 hh hScale hq hq' hm hRow hCode
  have hRawRows (a : Fin n) :
      twoSideRowMass (twoSidePhysicalMatrix n g (fun e=>r e-x e)) a≤12*S :=
    (physical_c4_difference_rows n g x r (fun e=>(hx e).1) (fun e=>(hr e).1) a).trans
      ((add_le_add (hrRow a) (hxRow a)).trans_eq (by ring))
  have hPrivateRows (a : Fin n) :
      twoSideRowMass (twoSidePhysicalMatrix n g (fun e=>x e-m e)) a≤12*S :=
    (physical_c4_difference_rows n g m x (fun e=>(hm e).1) (fun e=>(hx e).1) a).trans
      ((add_le_add (hxRow a) (hmRow a)).trans_eq (by ring))
  have hRawSup (e : CutEdge g) : |r e-x e|≤3 := by
    have hx2 := (hx e).2.trans (div_le_self (by norm_num) hH)
    exact abs_le.mpr ⟨by linarith only [(hr e).1,hx2],by linarith only [(hr e).2,(hx e).1]⟩
  have hRaw := physical_c4_transport n g x r q
    (q:=6) (δ:=3) (a:=60*S) (c:=72) (U:=10*S) (R:=12*S) (d₂:=2*h)
    (by norm_num) (by norm_num) (by positivity) (by norm_num) (by positivity)
    (by positivity) (by positivity) hRawSup
    ⟨(fun a b=>(hxMax a b).trans (div_le_self (by norm_num) hH)),
      (fun a=>(hxDiag a).trans (div_le_self (by positivity) hH)),
      hxGram,hxMass,hRawRows,hCode⟩
  have hPrivate := physical_c4_transport n g m x q
    (q:=6*d) (δ:=u) (a:=60*S*d) (c:=C) (U:=10*S) (R:=12*S) (d₂:=2*h)
    (by positivity) hu0 (by positivity) hC (by positivity) (by positivity)
    (by positivity) hDiff
    ⟨(fun a b=>by simpa only [d,div_eq_mul_inv,one_mul] using hmMax a b),
      (fun a=>by simpa only [d,div_eq_mul_inv,one_mul] using hmDiag a),
      hGram,hmMass,hPrivateRows,hCode⟩
  have hL (f k : CutEdge g→ℝ) : 0≤∑ e,|k e-f e| :=
    sum_nonneg (fun _ _=>abs_nonneg _)
  have hRawCost : 8*|A r-A x|≤60000*h*S*(∑ e,|r e-x e|) :=
    hRaw.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (physical_C4_raw_transport_coefficient hS hh)
      (show 0≤(2:ℝ) by norm_num)) (hL x r)).trans_eq (by ring))
  have hPrivateCost : 8*|A x-A m|≤24000*S*(d+C)*(∑ e,|x e-m e|) :=
    hPrivate.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (physical_C4_private_transport_coefficient hS hh hd0 hd hu0 hud huD hC)
      (show 0≤(2:ℝ) by norm_num)) (hL m x)).trans_eq (by ring))
  have hTriangle := mul_le_mul_of_nonneg_left (abs_sub_le (A r) (A x) (A m)) (show 0≤(8:ℝ) by norm_num)
  change 8*|A r-A m|≤60000*h*S*(∑ e,|r e-x e|)+24000*S*(d+C)*(∑ e,|x e-m e|)
  linarith only [hTriangle,hRawCost,hPrivateCost]

#print axioms physical_C4_raw_transport_coefficient
#print axioms physical_C4_private_transport_coefficient
#print axioms physical_C4_two_leg_price
end
end JSP960.TrueFourCycle
