module

public import SATTaggedBank
public import SATTaggedCover
public import SATTaggedDual
public import SATTaggedSupport
@[expose] public section

/-! Before the signed cut is paid, remove the two linear corrections
coming from the early terms, then transport the polynomial coefficients. -/
namespace Response.SATSign.Tagged.Packing
open Response.SAT Set Finset
local notation "refPrior" => Response.SATModel.Boundary.prior
local notation "S" => 1000000000000
def dir (ξ η : ℤ) : ℕ → ℤ
  | 0 => ξ
  | 1 => η
  | _+2 => 0

theorem dir_sum (ξ η : ℤ) (q : ℕ → ℝ) :
    ∑ i ∈ range 170, (dir ξ η i:ℝ)*q i = (ξ:ℝ)*q 0 + (η:ℝ)*q 1 := by
  rw [sum_range_succ' _ 169,sum_range_succ' _ 168]
  simp only [dir,Int.cast_zero,zero_mul,sum_const_zero,zero_add]
  exact add_comm _ _

def mixOK (c : Cut) (L W : List ℕ) (ξ η : ℤ) (s b : ℕ) :=
  (List.range 170).all fun i => decide (
    (c.gp i-dir ξ η i)*10^24 ≤
      (b:ℤ)*((S-(s:ℤ))*(L.getD i 0:ℤ)+(s:ℤ)*(W.getD i 0:ℤ)))

theorem mix_bound {c : Cut} {L W : List ℕ} {ξ η : ℤ} {s b : ℕ}
    (h : mixOK c L W ξ η s b = true) (hL : L.length = 170) (hW : W.length = 170)
    (q : ℕ → ℝ) (hq : ∀ i, 0 ≤ q i) :
    ∑ i ∈ range 170, (c.gp i:ℝ)*q i ≤
      (ξ:ℝ)*q 0 + (η:ℝ)*q 1 + ux b*((1-ux s)*read L q + ux s*read W q) := by
  simp only [mixOK,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  rw [← dir_sum,read,read,hL,hW,mul_sum,mul_sum,← sum_add_distrib,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have h' := Int.cast_le (R:=ℝ) |>.mpr (h i (mem_range.mp hi))
  push_cast at h'
  simp only [ux,Nat.cast_ofNat,coeff]
  linarith only [mul_le_mul_of_nonneg_right h' (hq i)]

theorem mixed_price {Γ : ChannelLaw} (hc : Calibrated refPrior Γ)
    (hm : 0.393 ≤ mixed Γ 2 0) {c : Cut} {L W : List ℕ} {ξ η : ℤ} {u s b : ℕ}
    (h : mixOK c L W ξ η s b = true) (hL : L.length = 170)
    (hW : W = shift S u L) (hu : 0 < u) (hu' : u ≤ S)
    (hs : ux s ∈ Icc (0:ℝ) 1) (hb : ux b ≤ highBluePsi (r Γ 1))
    (h₁ : ux u*ux s ≤ firstGap (r Γ 1) (r Γ 2))
    (h₂ : ux u*firstGap (r Γ 1) (r Γ 2) ≤ secondGap (r Γ 1) (r Γ 2)) :
    ∑ i ∈ range 170, (c.gp i:ℝ)*R Γ i ≤
      (ξ:ℝ)*R Γ 0 + (η:ℝ)*R Γ 1 + read L (fun i => rowP Γ (i+1)) := by
  subst W
  have hr (i : ℕ) : 0 ≤ R Γ i := highBlueR_nonneg Response.SATModel.Boundary.rate_pos.le Γ _ _
  refine le_trans (mix_bound h hL ((shift_length _ _ _).trans hL) _ hr) ?_
  exact add_le_add le_rfl (bulk hc hm (by decide : 0 < S) hu' hu hs
    (by unfold ux;positivity) hb h₁ h₂ L)

#print axioms mixed_price
end Response.SATSign.Tagged.Packing