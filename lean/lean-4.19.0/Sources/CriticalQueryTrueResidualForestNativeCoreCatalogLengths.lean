module

public import CriticalQueryTrueResidualForestNativeCoreIntensity
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def forestCoreCatalogLengths (G : SimpleGraph V) (K : Finset ℕ) : Finset (Finset V) :=
  univ.filter fun F => F.card ∈ K ∧ forestChordlessCycleSupport G F

theorem forest_core_catalog_lengths_weight (G : SimpleGraph V) (K : Finset ℕ) (q : ℝ) :
    (∑ F ∈ forestCoreCatalogLengths G K, q^F.card) =
    ∑ l ∈ K, q^l*(forestCoreCatalogLength G l).card := by
  classical
  let C := forestCoreCatalogLengths G K
  calc
    (∑ F ∈ C, q^F.card) =
        ∑ l ∈ K, ∑ F ∈ C.filter (fun Z=>Z.card=l),q^F.card := by
      symm
      apply sum_fiberwise_of_maps_to
      intro F hF
      exact (mem_filter.mp hF).2.1
    _ = _ := by
      apply sum_congr rfl
      intro l hl
      have he : C.filter (fun Z=>Z.card=l)=forestCoreCatalogLength G l := by
        ext Z
        simp only [C,forestCoreCatalogLengths,forestCoreCatalogLength,mem_filter,mem_univ,true_and]
        constructor
        · rintro ⟨⟨_,hZ⟩,hL⟩
          exact ⟨hL,hZ⟩
        · rintro ⟨hL,hZ⟩
          exact ⟨⟨hL ▸ hl,hZ⟩,hL⟩
      rw [he]
      calc
        (∑ F ∈ forestCoreCatalogLength G l, q^F.card) =
            ∑ _F ∈ forestCoreCatalogLength G l, q^l := by
          apply sum_congr rfl
          intro F hF
          rw [(mem_filter.mp hF).2.1]
        _ = _ := by simp [mul_comm]

theorem forest_core_catalog_additive_debt (G : SimpleGraph V) (K : Finset ℕ) (q nu : ℝ)
    (e : ℕ → ℝ)
    (h : ∀ l ∈ K, |q^l*(forestCoreCatalogLength G l).card-nu^l/(2*(l:ℝ))|≤e l) :
    |(∑ F ∈ forestCoreCatalogLengths G K, q^F.card) -
      (∑ l ∈ K,nu^l/(2*(l:ℝ)))|≤∑ l ∈ K,e l := by
  rw [forest_core_catalog_lengths_weight,← sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

#print axioms forest_core_catalog_lengths_weight
#print axioms forest_core_catalog_additive_debt
end
end JSP960.CriticalQuery.FixedSample
