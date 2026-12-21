module

public import ZigzagChargedResidualRate
@[expose] public section

/-! Uniform logarithmic-order activity budget for the residual
large-occupancy bound. -/
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

theorem residual_slot_ratio {x s : ℕ} (xp : 0 < x) (half : 2*s ≤ x) :
    (x:ℝ)/(x-s:ℕ) ≤ exp (2*(s:ℝ)/x) := by
  have xs : s < x := by omega
  have xn : 0 < (x:ℝ) := by exact_mod_cast xp
  have nn : 0 < ((x-s:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt xs
  have h : (s:ℝ) ≤ (x:ℝ)/2 := by
    have h : (2:ℝ)*s ≤ x := by exact_mod_cast half
    linarith
  apply (div_le_iff₀ nn).mpr
  have e := mul_le_mul_of_nonneg_right (add_one_le_exp (2*(s:ℝ)/x)) nn.le
  refine le_trans ?_ e
  rw [Nat.cast_sub xs.le,show 2*(s:ℝ)/x+1 = (2*(s:ℝ)+x)/x by field_simp,div_mul_eq_mul_div]
  apply (le_div_iff₀ xn).mpr
  have q := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) s)
  nlinarith only [q]

def chargedResidualConstant : ℝ := 8*exp 8+1+exp 2

theorem residualChargedActivity_window {x b : ℕ → ℕ} {a : ℝ} (h : Peak x b a) (ha : 1 < a) :
    ∀ᶠ i in atTop, ∀ (X : Type) [DecidableEq X], ∀ (V : Finset X) (rows cols : Finset (Finset X)) (s L : ℕ),
      V.card = x i → 4*(b i)*s ≤ x i → 4*(b i)*L ≤ x i →
      (∀ D ∈ rows, D ⊆ V) → (∀ D ∈ cols, D ⊆ V) →
      (∀ D ∈ rows, D.card ≤ b i) → (∀ D ∈ cols, D.card ≤ b i) →
      (rows : Set (Finset X)).PairwiseDisjoint id → (cols : Set (Finset X)).PairwiseDisjoint id →
      residualChargedActivity V rows cols (b i) (x i-s) L (1/(b i:ℝ))
        (fun c => 4*b i < 5*(cellVertices c).card) ≤ chargedResidualConstant*(b i:ℝ)^2 := by
  filter_upwards [peak_geometry h,charged_small_cell_budget h (exp_pos 4) zero_lt_one,
    scaledPlacementTerm_intermediate_window h ha zero_lt_one] with
    i hg smallBudget mid X _ V rows cols s L eq hs hL rsub csub rcap ccap rdis cdis
  obtain ⟨xp,hb,hlt,room,_,_⟩ := hg
  have bp : 0 < (b i:ℝ) := by exact_mod_cast (show 0 < b i by omega)
  have b1 : (1:ℝ) ≤ b i := by exact_mod_cast (show 1 ≤ b i by omega)
  have xn : 0 < (x i:ℝ) := by exact_mod_cast xp
  have half : 2*s ≤ x i := by nlinarith [Nat.mul_le_mul_right s (show 2 ≤ 4*b i by omega)]
  have left : s < x i := by omega
  have np : 0 < ((x i-s:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt left
  have rS : 2*(s:ℝ)/(x i:ℝ) ≤ 1/(2*(b i:ℝ)) := by
    apply (div_le_div_iff₀ xn (by positivity)).mpr
    have e : (4:ℝ)*b i*s ≤ x i := by exact_mod_cast hs
    linarith only [e]
  have rL : (L:ℝ)/((x i-s:ℕ):ℝ) ≤ 1/(2*(b i:ℝ)) := by
    apply (div_le_div_iff₀ np (by positivity)).mpr
    have e : (4:ℝ)*b i*L ≤ x i := by exact_mod_cast hL
    have q : (2:ℝ)*s ≤ x i := by exact_mod_cast half
    rw [Nat.cast_sub left.le]
    linarith
  have small : (V.card:ℝ)/(x i-s:ℕ)*exp (1/(b i:ℝ)+2) ≤ exp 4 := by
    rw [eq]
    refine (mul_le_mul_of_nonneg_right (residual_slot_ratio xp half) (exp_pos _).le).trans ?_
    rw [← exp_add]
    apply exp_le_exp.mpr
    have e : 1/(b i:ℝ) ≤ 1 := (div_le_one bp).mpr b1
    have e' : 1/(2*(b i:ℝ)) ≤ 1/2 := by
      apply (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<2)).mpr
      linarith
    linarith only [e,e',rS]
  have big : (V.card:ℝ)/(x i-s:ℕ)*exp (1/(b i:ℝ)+(L:ℝ)/(x i-s:ℕ)) ≤ exp (2/(b i:ℝ)) := by
    rw [eq]
    refine (mul_le_mul_of_nonneg_right (residual_slot_ratio xp half) (exp_pos _).le).trans ?_
    rw [← exp_add]
    apply exp_le_exp.mpr
    have e : 1/(2*(b i:ℝ))+1/(b i:ℝ)+1/(2*(b i:ℝ)) = 2/(b i:ℝ) := by ring
    linarith only [rS,rL,e]
  have B := residualChargedActivity_le V rows cols (L:=L) (by omega : 3 ≤ b i)
    (by rwa [eq]) (by rwa [eq]) rsub csub rcap ccap rdis cdis small big
  rw [eq] at B
  refine B.trans ?_
  have C := add_le_add (add_le_add_right smallBudget (8*exp 8*(b i:ℝ)^2))
    (mul_le_mul_of_nonneg_left mid (exp_pos 2).le)
  refine C.trans ?_
  unfold chargedResidualConstant
  have b2 : (1:ℝ) ≤ (b i:ℝ)^2 := by nlinarith only [b1,sq_nonneg ((b i:ℝ)-1)]
  have e := mul_le_mul_of_nonneg_left b2 (show 0 ≤ 1+exp 2 by positivity)
  linarith only [e]

end Response.Zigzag.Replica.FibreRepair
