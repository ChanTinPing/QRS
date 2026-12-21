module

public import DotRegularRawCore
public import DotRegularBluePins
public import DotRegularBlueGraph
@[expose] public section

/-! Quantitative lower side under independent uniform red-blue
augmentation for any literal vertexwise layout. -/
open Finset Equiv SimpleGraph
open scoped Classical
noncomputable section
namespace Response.Regular.DotOuter
attribute [local irreducible] Finset.univ

variable {n d D : ℕ}

abbrev LowBad (k : ℕ) (R : RawPair (socket n d)) : Prop := BadSimple k R

def AugmentBad (e : Fin n → (Fin D ≃ Fin d ⊕ Bool)) (k : ℕ)
    (R : RawPair (socket n d)) (P : Blue.Pairing n) : Prop :=
  ∃ H, realizes H (Blue.join e R.val P) ∧ ¬ H.Colorable k

def augmentMean (e : Fin n → (Fin D ≃ Fin d ⊕ Bool)) (k : ℕ) : ℝ :=
  (∑ R : RawPair (socket n d), ∑ P : Blue.Pairing n, if AugmentBad e k R P then 1 else 0) /
    ((Fintype.card (RawPair (socket n d)) : ℝ) * Fintype.card (Blue.Pairing n))

def cleanInverse (d : ℕ) : ℕ := 2 * (4*(d+3)+1)^(2*(4*(d+1)+6))

private theorem indicatorCount {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    (∑ x : Ω, if E x then (1:ℝ) else 0) = ((univ.filter E).card : ℝ) := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem clean_blue_for_bad_red (e : Fin n → (Fin D ≃ Fin d ⊕ Bool)) {k : ℕ}
    (R : RawPair (socket n d)) (hn : 2*(4*(d+1)+6)+8*(d+3) ≤ n)
    (hR : LowBad k R) :
    Fintype.card (Blue.Pairing n) ≤ cleanInverse d * #(univ.filter (AugmentBad e k R)) := by
  obtain ⟨G,real,bad⟩ := hR
  have reg : G.IsRegularOfDegree d := regular_of_realizes ⟨R.val,real⟩
  have deg (v : Fin n) : #(univ.filter (G.Adj v)) ≤ d := by
    rw [← neighborFinset_eq_filter,card_neighborFinset_eq_degree,reg.degree_eq]
  have base := Blue.clean_avoids_actual G.Adj hn deg
    (fun ⦃i j⦄ h => G.adj_symm h)
  refine base.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro P hP
  exact mem_filter.mpr ⟨mem_univ _,Blue.join_bad e real P (mem_filter.mp hP).2 bad⟩

set_option maxHeartbeats 360000 in
theorem bad_red_le_independent_augmentation (e : Fin n → (Fin D ≃ Fin d ⊕ Bool)) {k : ℕ}
    (τ : RawPair (socket n d)) (hn : 2*(4*(d+1)+6)+8*(d+3) ≤ n) :
    rawBadProbability (n:=n) (d:=d) k ≤ (cleanInverse d : ℝ) * augmentMean e k := by
  let m : ℝ := Fintype.card (RawPair (socket n d))
  let b : ℝ := Fintype.card (Blue.Pairing n)
  let C : ℝ := cleanInverse d
  let a (R : RawPair (socket n d)) : ℝ := if LowBad k R then 1 else 0
  let p (R : RawPair (socket n d)) (P : Blue.Pairing n) : ℝ :=
    if AugmentBad e k R P then 1 else 0
  have mpos : 0 < m := by
    have nm : Nonempty (RawPair (socket n d)) := ⟨τ⟩
    unfold m
    exact_mod_cast (Fintype.card_pos (α:=RawPair (socket n d)))
  have bpos : 0 < b := by
    let Q : RawPair (Blue.Port n) := ⟨fun x => (x.1,!x.2),
      by rintro ⟨v,i⟩; cases i <;> rfl,
      by rintro ⟨v,i⟩ h; cases i <;> cases h⟩
    have nb : Nonempty (Blue.Pairing n) := ⟨(Blue.rawEquiv n).symm Q⟩
    unfold b
    exact_mod_cast (Fintype.card_pos (α:=Blue.Pairing n))
  have localBound (R : RawPair (socket n d)) : b*a R ≤ C*(∑ P, p R P) := by
    by_cases h : LowBad k R
    · simp only [a,ite_eq_left h,mul_one,p,indicatorCount,b,C]
      exact_mod_cast clean_blue_for_bad_red e R hn h
    · simp only [a,ite_eq_right h,mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun P _ => by
        unfold p
        by_cases eP : AugmentBad e k R P <;> simp [eP]))
  have whole : b*(∑ R, a R) ≤ C * (∑ R, ∑ P, p R P) := by
    rw [mul_sum,mul_sum]
    exact sum_le_sum (fun R _ => localBound R)
  calc
    rawBadProbability (n:=n) (d:=d) k = (∑ R, a R)/m := by
      change ((univ.filter (BadSimple (n:=n) (d:=d) k)).card:ℝ)/m =
        (∑ R : RawPair (socket n d), if BadSimple k R then 1 else 0)/m
      exact congrArg (fun y : ℝ => y/m) (indicatorCount (BadSimple (n:=n) (d:=d) k)).symm
    _ = b*(∑ R, a R)/(m*b) := by
      rw [mul_comm b (∑ R,a R),mul_div_mul_right _ _ bpos.ne']
    _ ≤ C*(∑ R, ∑ P, p R P)/(m*b) :=
      div_le_div_of_nonneg_right whole (mul_nonneg mpos.le bpos.le)
    _ = _ := by unfold augmentMean C p m b; rw [mul_div_assoc]

#print axioms bad_red_le_independent_augmentation
end Response.Regular.DotOuter
