module

public import BookPrivateCavityBFLOuterInitial
public import RemovalTerminalLawEarlyTrackingBFLOuterPhysical
@[expose] public section

namespace JSP960.BookPrivateCavity
open Filter Real Asymptotics JSP960.RemovalTerminalLaw

set_option maxHeartbeats 1000000 in
theorem outer_one_step_numerical {A C U s t m Y d δ : ℝ} {k : ℕ}
    (hA : 0<A) (hC : 0≤C) (hU : 0<U) (hs : 0<s) (ht : s/2≤t)
    (hm : 0<m) (hd : 0<d) (hY0 : 0≤Y) (hY : Y≤2*U)
    (hδ : 0≤δ) (hδ1 : δ≤1/2) (hAs : A≤U*s) :
    let q := (k.choose 2:ℝ)
    let L := (1-δ)*d*m/3
    let r := 2*δ*d
    let H := Y*s
    let J := 3*k*(C*(U*s)/A)+1
    let D := 3*k*H/m+H*k*r/L
    let B := (H*(k*r+q)/L+H*q*(3/m)^2)/t
    J ≤ (3*k*C+1)*U*s/A ∧
    B ≤ U*(48*k*δ+24*q/d+36*q/m)/m ∧
    J*D/t^2 ≤ ((3*k*C+1)*72*k)*U^2/(A*m) := by
  dsimp only
  let q : ℝ := k.choose 2
  let L := (1-δ)*d*m/3
  let r := 2*δ*d
  let H := Y*s
  let J := 3*k*(C*(U*s)/A)+1
  let D := 3*k*H/m+H*k*r/L
  let B := (H*(k*r+q)/L+H*q*(3/m)^2)/t
  have ht0 : 0<t := (show 0<s/2 by positivity).trans_le ht
  have hL : 0<L := by dsimp [L]; exact div_pos (mul_pos (mul_pos (by linarith) hd) hm) (by norm_num)
  have hH : 0≤H := by dsimp [H]; positivity
  have hJ : 0≤J := by dsimp [J]; positivity
  have hJ1 : J≤(3*k*C+1)*U*s/A := by
    have hh := (le_div_iff₀ hA).mpr (show 1*A≤U*s by simpa using hAs)
    dsimp [J]
    linarith only [hh,show (3:ℝ)*↑k*(C*(U*s)/A) + U*s/A=(3*↑k*C+1)*U*s/A by ring]
  have hSL : s/t≤2 := (div_le_iff₀ ht0).mpr (by linarith only [ht])
  have hDL : d/L≤6/m := by
    apply (div_le_div_iff₀ hL hm).mpr
    dsimp [L]
    nlinarith only [mul_le_mul_of_nonneg_right hδ1 (show 0≤d*m by positivity)]
  have hIL : 1/L≤6/(d*m) := by
    apply (div_le_div_iff₀ hL (show 0<d*m by positivity)).mpr
    dsimp [L]
    nlinarith only [mul_le_mul_of_nonneg_right hδ1 (show 0≤d*m by positivity)]
  have hrL : r/L≤12*δ/m := by
    dsimp [r]
    have hh := mul_le_mul_of_nonneg_left hDL (show 0≤2*δ by positivity)
    convert hh using 1 <;> ring
  have hYt : Y*(s/t)≤4*U := by
    have hh := mul_le_mul hY hSL (by positivity) (by positivity)
    linarith only [hh]
  have hPair : (k*r+q)/L ≤ 12*k*δ/m+6*q/(d*m) := by
    rw [add_div]
    have h1 := mul_le_mul_of_nonneg_left hrL (show 0≤(k:ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hIL (show 0≤q by positivity)
    have he1 : (k:ℝ)*(r/L) = (k*r)/L := by ring
    have he2 : q*(1/L) = q/L := by ring
    rw [he1] at h1
    rw [he2] at h2
    exact add_le_add (by convert h1 using 1; ring) (by convert h2 using 1; ring)
  have hB : B≤U*(48*k*δ+24*q/d+36*q/m)/m := by
    have he : B=Y*(s/t)*((k*r+q)/L+q*(3/m)^2) := by dsimp [B,H]; ring
    rw [he]
    have hh := mul_le_mul hYt (add_le_add_left hPair (q*(3/m)^2))
      (by dsimp [q,r]; positivity) (by positivity)
    refine hh.trans_eq ?_
    field_simp
    ring
  have hD : D≤18*k*U*s/m := by
    have hHr : H*k*r/L ≤ H*k*(12*δ/m) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hrL (by positivity)
    have hHr' := hHr.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (show 12*δ≤(6:ℝ) by linarith only [hδ1]) hm.le) (show 0≤H*k by positivity))
    have he : 3*k*H/m+H*k*(6/m)=9*k*H/m := by ring
    have hh := (add_le_add_right hHr' (3*k*H/m)).trans_eq he
    refine hh.trans ?_
    have hHH := mul_le_mul_of_nonneg_right hY hs.le
    apply div_le_div_of_nonneg_right _ hm.le
    dsimp [H] at hh ⊢
    nlinarith only [mul_le_mul_of_nonneg_left hHH (show 0≤9*(k:ℝ) by positivity)]
  have hD0 : 0≤D := by dsimp [D,r]; positivity
  have hV : J*D/t^2≤((3*k*C+1)*72*k)*U^2/(A*m) := by
    have hh := div_le_div_of_nonneg_right
      (mul_le_mul hJ1 hD hD0 (by positivity)) (show 0≤t^2 by positivity)
    refine hh.trans ?_
    have hTT := pow_le_pow_left₀ (show 0≤s/t by positivity) hSL 2
    have he : ((3*(k:ℝ)*C+1)*U*s/A)*(18*k*U*s/m)/t^2 =
        ((3*k*C+1)*18*k)*U^2/(A*m)*(s/t)^2 := by
      field_simp

    rw [he]
    refine (mul_le_mul_of_nonneg_left hTT (show 0≤((3*(k:ℝ)*C+1)*18*k)*U^2/(A*m) by positivity)).trans_eq ?_
    ring
  exact ⟨hJ1,hB,hV⟩

end JSP960.BookPrivateCavity

