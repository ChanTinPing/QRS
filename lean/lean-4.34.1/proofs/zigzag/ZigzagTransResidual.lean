module

public import ZigzagTransMerge
@[expose] public section

/-! Pointwise cost inequalities. The extension normalizer cancels
without an asymptotic approximation to the exponential of that term.
Here k counts the total cap classes before thinning, not the total
number of classes. -/
open Finset Real
open scoped Classical Topology
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition
open Residue
variable {n b k : ℕ} {Y : Finset (Label n b)} {E F : ER.Edges n}
  {X : Graph n} {w : Graph n → ℝ}


open Hazard
variable {c : ℕ} {U : Finset (Block n)} {t : EdgeField n}
  {Z : Finset (Label n (c+1))} {r : ℝ}

def starUnit (c : ℕ) := 1/(2:ℝ)^c

def extension (n c k : ℕ) := (k:ℝ)*((n:ℝ)-c)*starUnit c

theorem star_le (h : Pack U F c) (E : ER.Edges n) :
    ((stars U E c).card:ℝ) ≤ (U.card:ℝ)*(n:ℝ) := by
  rw [star_count h]
  exact_mod_cast (card_le_card (show eligible U E ⊆ U ×ˢ (univ : Finset (Fin n))
    from filter_subset _ _)).trans (by rw [card_product,card_univ,Fintype.card_fin])

theorem star_shortfall (h : Pack U F c) (E : ER.Edges n) (k : ℕ) :
    extension n c k - (stars U E c).card*starUnit c ≤
      (((k:ℝ)-U.card)*n + U.card*(c:ℝ) + (E.card:ℝ)*4)*starUnit c := by
  rw [extension,star_count h,← sub_mul]
  apply mul_le_mul_of_nonneg_right _ (by unfold starUnit; positivity)
  have a := eligible_count h E
  have b : (U.card:ℝ)*n ≤ (eligible U E).card + U.card*(c:ℝ) + (E.card:ℝ)*4 := by
    exact_mod_cast a
  nlinarith only [b,mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) c)]

def principal (Y : Finset (Label n b)) (F : ER.Edges n) (r : ℝ) :=
  ((b.choose 2:ℝ)*r + 8*fair b) * (F.card * Uniform.intensity n b) +
    4*rowsCost Y F

theorem lower_cost (hl : c+1 ≤ n) (h : Valid Z E t r U) (hk : U.card ≤ k) :
    let F := E \ Zigzag.holes Z
    deficit Z U E t r (extension n c k) ≤ fieldError Z E t + principal Z F r +
      (k:ℝ)*c*starUnit c + 2*((k:ℝ)*n)*starUnit c^2 + 2*extraCost Z U F := by
  intro F
  let S := stars U (F ∪ Zigzag.holes Z) c
  have su : (S.card:ℝ) ≤ (k:ℝ)*n := (star_le h.pack _).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity))
  have pos : 0 ≤ starUnit c := by unfold starUnit; positivity
  have sa := mul_le_mul_of_nonneg_right su pos
  have sb := mul_le_mul_of_nonneg_right su (sq_nonneg (starUnit c))
  have pl := h.pack.large
  have hb := budget_le (F := F) (show 2 ≤ c+1 by omega) hl (sdiff_subset.trans h.sub) Z
  have hp : 0 ≤ ((c+1).choose 2:ℝ)*r + 8*fair (c+1) :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) h.small.hr)
      (mul_nonneg (by norm_num) (fair_pos _).le)
  have hx := mul_le_mul_of_nonneg_left hb hp
  unfold deficit anchor lowerExponent principal extension
  dsimp only
  unfold savingFloor forcedPay
  unfold S at sa sb
  unfold F at *
  unfold starUnit at sa sb ⊢
  linarith only [sa,sb,hb,hx]

def starResidual (Z : Finset (Label n (c+1))) (U : Finset (Block n)) (F : ER.Edges n)
    (r : ℝ) (k : ℕ) :=
  (((k:ℝ)-U.card)*n + U.card*(c:ℝ) + ((F ∪ Zigzag.holes Z).card:ℝ)*4)*starUnit c +
    U.card*(n:ℝ)*(c*r*starUnit c) +
    (((c+1).choose 2 * 4 : ℕ):ℝ)*(4/(2:ℝ)^c)*
      (U.card*(n:ℝ)*starUnit c+2*(expected n (c+1) + dirt Z))

theorem star_residual (h : Pack U F c) (hr : 0 ≤ r) (k : ℕ) :
    extension n c k - starCredit Z U F r ≤ starResidual Z U F r k := by
  let H := F ∪ Zigzag.holes Z
  have a := star_shortfall h H k
  have u := star_le h H
  have e := mul_le_mul_of_nonneg_right u
    (show 0 ≤ c*r*starUnit c by unfold starUnit; positivity)
  have d := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u
    (show 0 ≤ starUnit c by unfold starUnit; positivity))
    (show 0 ≤ (((c+1).choose 2 * 4 : ℕ):ℝ)*(4/(2:ℝ)^c) by positivity)
  unfold H at *
  unfold starCredit starResidual
  dsimp only
  unfold starUnit at a d e ⊢
  simp only [div_eq_mul_inv] at a d e ⊢
  linarith only [a,d,e]
#print axioms lower_cost

end Response.Zigzag.Replica.FibreRepair.Transition
end
