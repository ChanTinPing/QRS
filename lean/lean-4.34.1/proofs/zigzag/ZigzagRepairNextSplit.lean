module

public import ZigzagRepairNextPlacement
@[expose] public section

/-! Split arbitrary pairs of residual templates into the sparse
calculation and the large-overlap contribution after the one-sided
restrictions. The latter is a deterministic sum over permutations. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair

open Residue Slots
variable {n b k : ℕ}

variable {G : Graph n} {K : ℕ} {room : Block n → Prop} {θ β ε C : ℝ}

namespace Trial

def shortCost (a d : Trial G b K room) (θ β : ℝ) (Ω : a.Site → Finset d.Site) :=
  (∑ σ, ∑ τ ∈ Ω σ,
    doubleMass (a.blocksAt σ) (d.blocksAt τ) a.V d.V (b-1) θ β /
      (singleMass (a.blocksAt σ) a.V (b-1) θ β * singleMass (d.blocksAt τ) d.V (b-1) θ β)) /
      ((a.V.card.factorial:ℝ) * d.V.card.factorial)

def longCost (a d : Trial G b K room) (Λ : a.Site → Finset d.Site) :=
  (∑ σ, ∑ τ ∈ Λ σ,
    (2:ℝ)^(internal (d.blocksAt τ) ∩ internal (a.blocksAt σ)).card) /
      ((a.V.card.factorial:ℝ) * d.V.card.factorial)

def compatible (a d : Trial G b K room) (A : a.Site → Graph n → Prop) (B : d.Site → Graph n → Prop)
    (Ω Λ : a.Site → Finset d.Site) : Prop :=
  ∀ σ τ X, A σ X → B τ X → Disjoint X.val (internal (a.blocksAt σ)) →
    Disjoint X.val (internal (d.blocksAt τ)) → τ ∈ Ω σ ∨ τ ∈ Λ σ

private theorem split_fin {J : Type} [Fintype J] (S T : Finset J) (p q r : J → ℝ)
    (nonneg : ∀ j, 0 ≤ p j) (left : ∀ j, p j ≤ q j) (right : ∀ j, p j ≤ r j)
    (cut : ∀ j, j ∉ S → j ∉ T → p j = 0) :
    (∑ j, p j) ≤ (∑ j ∈ S, q j) + ∑ j ∈ T, r j := by
  have e (U : Finset J) : univ.filter (· ∈ U) = U := by ext; simp
  conv_rhs => rw [← e S,← e T,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  split_ifs with s t t
  · exact (left j).trans (le_add_of_nonneg_right ((nonneg j).trans (right j)))
  · simpa only [add_zero] using left j
  · simpa only [zero_add] using right j
  rw [cut j s t,zero_add]

private theorem clipped_support {P : Finset (Block n)} {V : Block n} {D : Graph n → Prop}
    {X : Graph n} (h : clipped P V b θ β D X ≠ 0) :
    D X ∧ Disjoint X.val (internal P) := by
  by_cases hd : D X
  · refine ⟨hd,?_⟩
    by_contra dis
    simp [clipped,hd,patchDensity,patchTerm_eq,dis] at h
  simp [clipped,hd] at h

theorem retained_pair (a d : Trial G b K room)
    (A : a.Site → Graph n → Prop) (B : d.Site → Graph n → Prop)
    (Ω Λ : a.Site → Finset d.Site)
    (hh : a.compatible d A B Ω Λ) (ht : 0 ≤ θ) (hp : 0 ≤ β) (hc : 0 ≤ C)
    (cap : ∀ τ X, B τ X → patchDensity (d.blocksAt τ) d.V (b-1) θ β X ≤
      C * 2^(internal (d.blocksAt τ)).card) :
    finiteMean (fun X => a.retained θ β A X * d.retained θ β B X) ≤
      a.shortCost d θ β Ω + C * a.longCost d Λ := by
  rw [retained_second,shortCost,longCost,← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun σ _ => ?_) (by positivity)
  rw [mul_sum]
  apply split_fin
  · intro τ
    exact div_nonneg (sum_nonneg fun X _ =>
      mul_nonneg (clipped_nonneg ..) (clipped_nonneg ..)) (by positivity)
  · intro τ
    exact clipped_sparse ..
  · intro τ
    exact clipped_large _ _ _ _ _ ht hp _ _ hc (cap τ)
  intro τ hσ hτ
  unfold finiteMean
  rw [sum_eq_zero,zero_div]
  intro X _
  by_contra nz
  obtain ⟨ha,hp⟩ := clipped_support (left_ne_zero_of_mul nz)
  obtain ⟨hd,hq⟩ := clipped_support (right_ne_zero_of_mul nz)
  exact (hh σ τ X ha hd hp hq).elim hσ hτ

end Trial

#print axioms Trial.retained_pair

end Response.Zigzag.Replica.FibreRepair
