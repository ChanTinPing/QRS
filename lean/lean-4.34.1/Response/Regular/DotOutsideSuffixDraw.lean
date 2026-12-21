module

public import Mathlib.Algebra.BigOperators.Field
public import Response.Regular.DotOutsideDraw
public import Response.Regular.DotOutsideSuffix
@[expose] public section

/-! On a uniformly permuted physical socket reservoir, after revealing a
prefix, one or two fresh slots are an exact conditional uniform draw. -/

open Equiv Finset
noncomputable section
namespace Response.Regular.DotOuter

def laterSlots (N used : ℕ) : Finset (Fin N) := univ.filter fun i => used ≤ (i:ℕ)

theorem uniform_suffix_single {N used : ℕ}
    (f : ({i : Fin N // (i:ℕ)<used} → Fin N) → Fin N → ℝ)
    (u i : Fin N) (hu : used ≤ (u:ℕ)) (hi : used ≤ (i:ℕ)) :
    (∑ σ : Equiv.Perm (Fin N), f (prefixFn used σ) (σ u)) =
      ∑ σ : Equiv.Perm (Fin N), f (prefixFn used σ) (σ i) := by
  let π := Equiv.swap u i
  have h := perm_sum_comp π (fun σ => f (prefixFn used σ) (σ u))
  rw [← h]
  refine sum_congr rfl fun σ _ => ?_
  have same : prefixFn used (π.trans σ) = prefixFn used σ := by
    funext x
    change σ (π x.val) = σ x.val
    have un : x.val ≠ u := by intro eq; have z := congrArg Fin.val eq; have := x.property; omega
    have inn : x.val ≠ i := by intro eq; have z := congrArg Fin.val eq; have := x.property; omega
    rw [Equiv.swap_apply_of_ne_of_ne un inn]
  rw [same]
  change f (prefixFn used σ) (σ (π u)) = f (prefixFn used σ) (σ i)
  rw [Equiv.swap_apply_left]

theorem suffix_single_sum {N used : ℕ}
    (f : ({i : Fin N // (i:ℕ)<used} → Fin N) → Fin N → ℝ)
    (u : Fin N) (hu : used ≤ (u:ℕ)) :
    (∑ σ : Equiv.Perm (Fin N), (∑ j ∈ (laterSlots N used).map σ.toEmbedding,
      f (prefixFn used σ) j) / ((laterSlots N used).card:ℝ)) =
      ∑ σ : Equiv.Perm (Fin N), f (prefixFn used σ) (σ u) := by
  let P := laterSlots N used
  have um : u ∈ P := by simp [P,laterSlots,hu]
  have cpos : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr (show P.Nonempty from ⟨u,um⟩)
  change (∑ σ : Equiv.Perm (Fin N), (∑ j ∈ P.map σ.toEmbedding, f (prefixFn used σ) j) / (P.card:ℝ)) = _
  simp only [sum_map, Equiv.toEmbedding_apply,←sum_div]
  rw [sum_comm]
  have H : (∑ i ∈ P, ∑ σ : Equiv.Perm (Fin N), f (prefixFn used σ) (σ i)) =
      ∑ _ ∈ P, ∑ σ : Equiv.Perm (Fin N), f (prefixFn used σ) (σ u) := by
    refine sum_congr rfl fun i hi => (uniform_suffix_single f u i hu ?_).symm
    exact (mem_filter.mp hi).2
  rw [H, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ cpos.ne']

theorem suffix_pair_sum {N used : ℕ}
    (f : ({i : Fin N // (i:ℕ)<used} → Fin N) → Fin N → Fin N → ℝ)
    (u v : Fin N) (hu : used ≤ (u:ℕ)) (hv : used ≤ (v:ℕ)) (huv : u ≠ v) :
    (∑ σ : Equiv.Perm (Fin N), distinctDraw ((laterSlots N used).map σ.toEmbedding)
      (f (prefixFn used σ))) =
      ∑ σ : Equiv.Perm (Fin N), f (prefixFn used σ) (σ u) (σ v) := by
  let P := laterSlots N used
  have um : u ∈ P := by simp [P,laterSlots,hu]
  have vm : v ∈ P := by simp [P,laterSlots,hv]
  have cpos : (1:ℝ) < P.card := by
    exact_mod_cast one_lt_card.mpr ⟨u,um,v,vm,huv⟩
  have c0 : 0 < (P.card:ℝ) := by linarith
  have c1 : 0 < (P.card:ℝ)-1 := by linarith
  have sumE :
      (∑ σ : Equiv.Perm (Fin N), ∑ i ∈ P, ∑ j ∈ P.erase i, f (prefixFn used σ) (σ i) (σ j)) =
        (∑ i ∈ P, ∑ j ∈ P.erase i, ∑ σ : Equiv.Perm (Fin N), f (prefixFn used σ) (σ i) (σ j)) := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_comm
  have sf (σ : Equiv.Perm (Fin N)) :
      distinctDraw (P.map σ.toEmbedding) (f (prefixFn used σ)) =
        (∑ i ∈ P, ∑ j ∈ P.erase i, f (prefixFn used σ) (σ i) (σ j)) /
          ((P.card:ℝ)*((P.card:ℝ)-1)) := by
    unfold distinctDraw
    rw [card_map,sum_map]
    congr 1
    refine sum_congr rfl (fun i _ => ?_)
    rw [← map_erase,sum_map]
    rfl
  change (∑ σ : Equiv.Perm (Fin N), distinctDraw (P.map σ.toEmbedding) _) = _
  simp_rw [sf]
  rw [← sum_div,sumE]
  have H : (∑ i ∈ P, ∑ j ∈ P.erase i, ∑ σ, f (prefixFn used σ) (σ i) (σ j)) =
      ∑ i ∈ P, ∑ _j ∈ P.erase i, ∑ σ, f (prefixFn used σ) (σ u) (σ v) := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    exact (uniform_suffix_pair f u v i j hu hv (mem_filter.mp hi).2
      (mem_filter.mp (mem_of_mem_erase hj)).2 huv (Ne.symm (mem_erase.mp hj).1)).symm
  rw [H]
  have C (i : Fin N) (hi : i ∈ P) : ((P.erase i).card:ℝ) = (P.card:ℝ)-1 := by
    rw [← card_erase_add_one hi,Nat.cast_add,Nat.cast_one]
    ring
  have K : (∑ i ∈ P, ∑ _j ∈ P.erase i, ∑ σ, f (prefixFn used σ) (σ u) (σ v)) =
       ((P.card:ℝ)*((P.card:ℝ)-1)) * ∑ σ, f (prefixFn used σ) (σ u) (σ v) := by
    calc
      _ = ∑ i ∈ P, ((P.card:ℝ)-1) * ∑ σ, f (prefixFn used σ) (σ u) (σ v) := by
        refine sum_congr rfl fun i hi => ?_
        rw [sum_const,nsmul_eq_mul,C i hi]
      _ = _ := by simp [nsmul_eq_mul,mul_assoc]
  rw [K,mul_div_cancel_left₀ _ (mul_pos c0 c1).ne']

#print axioms suffix_single_sum
#print axioms suffix_pair_sum
end Response.Regular.DotOuter
