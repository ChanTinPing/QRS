module

public import ZigzagWeightedCells
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
@[expose] public section

/-! Expansion by repeated columns. Every occupied column after the
first hit costs a factor two per repetition. A random subset of the
columns reconstructs this factor, leaving a product of independent
one-column exponential bounds. -/
open Finset Real
open scoped Classical
noncomputable section
namespace Response.Zigzag.Replica.FibreRepair.Transition

variable {I J : Type} [Fintype J] [DecidableEq J]


def repetitions (key : I → J) (A : Finset I) := A.card - (A.image key).card

theorem fibre_count (K : Finset J) :
    2^(Fintype.card J - K.card) ≤
      (univ.powerset.filter (fun B : Finset J => K ⊆ B)).card := by
  let g := fun B : Finset J => B ∪ K
  have h : ((univ \ K).powerset.image g) ⊆ univ.powerset.filter (fun B => K ⊆ B) := by
    intro B h
    obtain ⟨S,_,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),subset_union_right⟩
  have inj : Set.InjOn g (↑(univ \ K).powerset) := by
    intro A ha B hb e
    have f (D : Finset J) (hd : D ∈ (univ \ K).powerset) : g D \ K = D := by
      ext j
      simp only [g,mem_sdiff,mem_union]
      exact ⟨fun t => t.1.resolve_right t.2,fun t => ⟨Or.inl t,
        (mem_sdiff.mp (mem_powerset.mp hd t)).2⟩⟩
    exact (f _ ha).symm.trans ((congrArg (· \ K) e).trans (f _ hb))
  have c := card_le_card h
  rwa [card_image_of_injOn inj,card_powerset,card_sdiff_of_subset (subset_univ _),card_univ] at c

theorem fibre_expansion (key : I → J) (a : I → ℝ) (hn : ∀ i, 0 ≤ a i) (A : Finset I) :
    (2:ℝ)^(Fintype.card J) * (2^repetitions key A * ∏ i ∈ A, a i) ≤
      ∑ B ∈ (univ : Finset J).powerset, ∏ i ∈ A, (if key i ∈ B then 2*a i else 0) := by
  let K := A.image key
  have eq : Fintype.card J + repetitions key A = (Fintype.card J - K.card) + A.card := by
    have hi : K.card ≤ A.card := card_image_le
    have hj : K.card ≤ Fintype.card J := card_le_univ _
    change Fintype.card J + (A.card-K.card) = _
    omega
  rw [← mul_assoc,← pow_add,eq,pow_add,mul_assoc]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun B => K ⊆ B) _)
    (fun B _ _ => prod_nonneg fun i _ => by split <;> positivity [hn i]))
  have f : (2:ℝ)^(Fintype.card J-K.card) ≤
      ((univ.powerset.filter (fun B : Finset J => K ⊆ B)).card:ℝ) := by
    exact_mod_cast fibre_count K
  refine (mul_le_mul_of_nonneg_right f (mul_nonneg (by positivity)
    (prod_nonneg fun _ _ => hn _))).trans_eq ?_
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro B hb
  rw [← prod_const,← prod_mul_distrib]
  exact prod_congr rfl fun i hi => (ite_eq_left ((mem_filter.mp hb).2
    (mem_image_of_mem key hi))).symm

#print axioms fibre_expansion

end Response.Zigzag.Replica.FibreRepair.Transition
end
