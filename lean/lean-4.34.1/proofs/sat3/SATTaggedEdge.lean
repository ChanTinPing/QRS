module

public import SATTaggedFee
public import SATTaggedMajor
public import SATTaggedCurveValue
@[expose] public section

/-! Each adaptive slab uses a single fixed profile. The slopes may
vary along x, but they must not depend on the queried ordinate. -/
noncomputable section
namespace Response.SATSign.Tagged.Packing
open Set Finset

def bundle (S D Q r : Nat) (U V K A B C : List Nat) :=
  envelope (signed S U V) (KernelVal S K) (column A ((D:ℝ)/Q) S)
      (column B ((D:ℝ)/Q) S) (column C ((D:ℝ)/Q) S) r

def edge (N S m t : Nat) (U K : List Nat) (x y : Knot) :=
  let p := roundCurv U N x.i
  let q := roundCurv (0::K) N x.i
  decide (x.i ≤ y.i) &&
  fee N S m p q x.i y.i x.h y.h x.pos x.neg t &&
  fee N S m p q x.i y.i x.h y.h y.pos y.neg t

theorem edge_sound {N S D Q r m t : Nat} {x y : Knot} {U V K A B C : List Nat}
    (hN : 0 < N) (hS : 0 < S) (hQ : 0 < Q)
    (hl : U.length = V.length) (hB : B.length = r) (hm : D*fractionSum 2 B ≤ Q*m)
    (hx : 0 < x.i) (hy : y.i ≤ N)
    (h : edge N S m t U K x y = true)
    {z a b w : ℝ} (hw : w ∈ Icc (0:ℝ) 1) (hz : 0 < z)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (he : z^2 = a*(x.xx N)^2+b*(y.xx N)^2)
    (h₁ : -allowance S x.pos x.neg ≤ node (bundle S D Q r U V K A B C) (x.xx N) w (x.zz S))
    (h₂ : -allowance S y.pos y.neg ≤ node (bundle S D Q r U V K A B C) (y.xx N) w (y.zz S)) :
    -(t:ℝ)/S ≤ node (bundle S D Q r U V K A B C) z w (a*x.zz S+b*y.zz S) := by
  simp only [edge,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hxy,hL⟩,hR⟩ := h
  have hy' := hx.trans_le hxy
  have hu := curve_bound (U:=U) (S:=S) (signedAt S U V) (fun i =>
    div_le_div_of_nonneg_right (sub_le_self _ (by unfold coeff; positivity)) (by positivity))
    hN (hxy.trans hy)
  have hk := curve_bound (U:=0::K) (S:=S) (scaledAt S (0::K)) (fun _ => le_rfl)
    hN (hxy.trans hy)
  have hK : KernelVal S K = highPoly (range (0::K).length) (scaledAt S (0::K)) id :=
    unsigned_eq _ _
  have hE := major hS hQ hB hm
  have hm' := mul_le_mul hk hE (sum_nonneg fun i _ => by unfold column coeff; positivity)
    (by positivity)
  have h₃ : x.xx N ≤ y.xx N :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hxy) (by positivity)
  have h₄ : y.xx N ≤ 1 := (div_le_one (by positivity : 0 < (N:ℝ))).2 (Nat.cast_le.mpr hy)
  unfold bundle at h₁ h₂ ⊢
  rw [signed_eq S hl,hK] at h₁ h₂ ⊢
  have hc := charged_pair _ _ _ _ _ _ _ _ _ _ hw ha hb hab
    (by unfold Knot.xx;positivity) (by unfold Knot.xx;positivity) hz he h₃ h₄
    (fun _ _ => by unfold column coeff;positivity)
    (fun _ _ => by unfold column coeff;positivity)
    (add_le_add hu hm') h₁ h₂
  refine le_trans ?_ hc
  rw [le_sub_iff_add_le,le_sub_iff_add_le]
  rw [add_right_comm]
  exact le_min (fee_sound hN hS hxy hL) (fee_sound hN hS hxy hR)

#print axioms edge_sound
end Response.SATSign.Tagged.Packing
