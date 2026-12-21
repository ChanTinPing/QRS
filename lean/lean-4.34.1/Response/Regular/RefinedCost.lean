module

public import Response.Regular.SingleBlock
public import Response.Regular.StarSinglePin
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {d : ℕ}

def bareGradient (p : ℝ) (T : Labels C → Labels C → ℝ) (a : Labels C)
    (I J : Finset (Option C)) :=
  retainedSite Prod.fst Prod.snd I J (slotShift p T a)

def mixedCost (p : ℝ) (d : ℕ) (T : Labels C → Labels C → ℝ) (a : Labels C)
    (z M : ℝ) (I J : Finset (Option C)) :=
  let r := I.card + J.card
  let n := ((d+1:ℕ):ℝ)
  (2:ℝ)^r * (M^r * exp (2+(r:ℝ)-n*(1-pinAvoid p T a z I J)) *
    (2*(n*bareGradient p T a I J)*(n*pinGradient p T a M I J)))

def refinedCost (p : ℝ) (d : ℕ) (T : Labels C → Labels C → ℝ) (a : Labels C)
    (z M : ℝ) (I J : Finset (Option C)) :=
  let L := setCost p d T a z M I J
  if hardCount a.1 I + hardCount a.2 J ≤ 1 then min L (mixedCost p d T a z M I J) else L

theorem refined_le (p : ℝ) (T : Labels C → Labels C → ℝ) (a : Labels C)
    (z M : ℝ) (I J : Finset (Option C)) :
    refinedCost p d T a z M I J ≤ setCost p d T a z M I J := by
  unfold refinedCost
  dsimp only
  split
  · exact min_le_left _ _
  · exact le_rfl

theorem refined_cost (p : ℝ) (T : Labels C → Labels C → ℝ) (a : Labels C)
    (z : ℝ) {M : ℝ} (hm : 1 ≤ M)
    (cap : ∀ I ∈ starSets a.1, ∀ J ∈ starSets a.2,
      ((d+1:ℕ):ℝ)*pinActive p T a z I J ≤ ((I.card+J.card:ℕ):ℝ)*M) :
    pinCost p d T a z ≤ ∑ I ∈ starSets a.1, ∑ J ∈ starSets a.2, refinedCost p d T a z M I J := by
  let R := starRule (Fin (d+1)) a.1
  let S := starRule (Fin (d+1)) a.2
  let f := fun (_ : Fin (d+1)) b (_ _ : Bool) => letterBase p a b
  let g := fun (_ : Fin (d+1)) => slotShift p T a
  let m := fun u v => twiceMarked Finset.univ (siteSum R S Prod.fst Prod.snd f u v)
    (siteSum R S Prod.fst Prod.snd g u v) z
  refine (selection_sum (covers_star (d+1) a.1) (covers_star (d+1) a.2) m).trans ?_
  refine Finset.sum_le_sum fun I i => Finset.sum_le_sum fun J j => ?_
  have e := charged_block (starView (d+1) a.1) (starView (d+1) a.2) I J
    Prod.fst Prod.snd f g hm z
  simp only [f,g,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  have l := mul_le_mul_of_nonneg_left (e (cap I i J j))
    (by positivity : 0 ≤ (2:ℝ)^(I.card+J.card))
  unfold refinedCost
  dsimp only
  split
  next few =>
    refine le_min l ?_
    have b := single_block (starView (d+1) a.1) (starView (d+1) a.2) I J
      Prod.fst Prod.snd (fun b _ _ => letterBase p a b) (slotShift p T a) hm z
      (fun ne => star_single_pin a I J few ne)
    simp only [Fintype.card_fin] at b
    exact mul_le_mul_of_nonneg_left (b (cap I i J j))
      (by positivity : 0 ≤ (2:ℝ)^(I.card+J.card))
  next => exact l

end Response.Regular
