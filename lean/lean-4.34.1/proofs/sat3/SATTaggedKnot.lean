module

public import SATTaggedPriceInput
public import SATTaggedPriceColumn
public import SATTaggedGrid
@[expose] public section

/-! Verify all ordinates (not just integer ordinates) at an outer knot. -/
noncomputable section
namespace Response.SATSign.Tagged.Packing
open Set Finset

structure Knot where
  i : Nat
  h : Nat
  a : Nat
  p : Nat
  q : Nat
  pos : Nat
  neg : Nat
  c : Nat

def Knot.test (x : Knot) (N S Q D b L M : Nat) (T : Row) (U V K : List Nat) : Bool :=
  decide (0 < x.i ∧ x.i ≤ N) &&
  pretest N S M U V K x.i x.h x.a x.p x.q x.pos x.neg x.c &&
  tests b L N T (rates N S Q D x.i x.h x.a x.p x.q)

def Knot.xx (x : Knot) (N : Nat) : ℝ := (x.i:ℝ)/N

def Knot.zz (x : Knot) (S : Nat) : ℝ := (x.h:ℝ)/S

def KernelVal (S : Nat) (K : List Nat) (z : ℝ) := evalAt z (0::K)/S

set_option maxHeartbeats 1200000 in
theorem knot_sound {N S Q D b L M r : Nat} {T : Row} {x : Knot}
    {U V K A B C : List Nat}
    (hN : 0 < N) (hS : 0 < S) (hQ : 0 < Q)
    (hA : A.sum ≤ L) (hB : B.sum ≤ L) (hC : C.sum ≤ L)
    (ha : A.length = r) (hb : B.length = r) (hc : C.length = r)
    (hT : T = assembled A B C N b)
    (ht : x.test N S Q D b L M T U V K = true)
    (hf : ∀ z ∈ Icc (0:ℝ) 1,
      let d := (D:ℝ)/Q
      (∀ i ∈ range r, 0 ≤ column A d S i + column B d S i*KernelVal S K z -
        column C d S i*z^2) ∧
      (∑ i ∈ range r, (column A d S i + column B d S i*KernelVal S K z -
        column C d S i*z^2)) ≤ (M:ℝ)/S)
    {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    let d := (D:ℝ)/Q;
    -allowance S x.pos x.neg ≤
      node (envelope (signed S U V) (KernelVal S K) (column A d S)
        (column B d S) (column C d S) r) (x.xx N) y (x.zz S) := by
  simp only [Knot.test,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨⟨⟨hi,hi'⟩,hp⟩,htest⟩ := ht
  obtain ⟨h₁,h₂,h₃,h₄⟩ := pretest_sound hN hS hi' hp
  have hx : x.xx N ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold Knot.xx; positivity, (div_le_one (by positivity : 0 < (N:ℝ))).2
      (by exact_mod_cast hi')⟩
  obtain ⟨h₅,h₆⟩ := hf (1-(x.xx N)^2)
    ⟨sub_nonneg.mpr (pow_le_one₀ hx.1 hx.2),sub_le_self _ (sq_nonneg _)⟩
  let d := (D:ℝ)/Q
  let e := x.c/(S:ℝ) - allowance S x.pos x.neg
  have hw := price_column (P := signed S U V) (K := KernelVal S K) (e := e)
    hN hS hQ hi hA hB hC ha hb hc hT htest h₁ h₂ h₃
  have hh := interpolate_inner (signed S U V) (KernelVal S K)
    (column A d S) (column B d S) (column C d S) r N
    (L := x.zz S) hN h₅ h₆ hw hy
  refine le_trans ?_ hh
  unfold e Knot.zz
  linarith only [h₄]

#print axioms knot_sound
end Response.SATSign.Tagged.Packing