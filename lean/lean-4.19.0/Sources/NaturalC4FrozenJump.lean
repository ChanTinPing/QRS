module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
@[expose] public section

/-! Identities for a frozen-center jump of the signed four-cycle statistic. -/

open scoped BigOperators

namespace JSP960.NaturalC4

open Finset

private theorem prod_sub_one_of_card_le_two {E : Type*} [DecidableEq E]
    (s : Finset E) (B : E → ℝ) (hs : s.card ≤ 2) :
    (∏ e ∈ s, (B e - 1)) =
      (∏ e ∈ s, B e) - (∑ e ∈ s, ∏ f ∈ s.erase e, B f) +
        (if s.card = 2 then 1 else 0) := by
  have hcard : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hcard with h | h | h
  · obtain rfl := card_eq_zero.mp h
    simp
  · obtain ⟨e, rfl⟩ := card_eq_one.mp h
    simp
  · obtain ⟨e, f, hef, rfl⟩ := card_eq_two.mp h
    simp [hef, Ne.symm hef, erase_insert_of_ne]
    ring

/-- At a fixed center, deleting at most two edges of a cycle gives its
single-edge derivatives and the simultaneous two-edge correction. -/
theorem frozen_product_jump {E : Type*} [DecidableEq E]
    (C S : Finset E) (B : E → ℝ) (hSC : S ⊆ C) (hS : S.card ≤ 2) :
    (∏ e ∈ C, (B e - (if e ∈ S then 1 else 0))) - (∏ e ∈ C, B e) =
      -(∑ e ∈ S, ∏ f ∈ C.erase e, B f) +
        (if S.card = 2 then ∏ f ∈ C \ S, B f else 0) := by
  let b := fun e => B e - (if e ∈ S then 1 else 0)
  let P := ∏ f ∈ C \ S, B f
  have hOutside : (∏ f ∈ C \ S, b f) = P := by
    refine prod_congr rfl fun f hf => ?_
    simp [b, (mem_sdiff.mp hf).2]
  have hInside : (∏ f ∈ S, b f) = ∏ f ∈ S, (B f - 1) := by
    refine prod_congr rfl fun f hf => ?_
    simp [b, hf]
  have hErase (e : E) (he : e ∈ S) :
      (∏ f ∈ C.erase e, B f) = P * ∏ f ∈ S.erase e, B f := by
    have hsub : S.erase e ⊆ C.erase e := fun _ hf =>
      mem_erase.mpr ⟨(mem_erase.mp hf).1, hSC (mem_erase.mp hf).2⟩
    have hdiff : C.erase e \ S.erase e = C \ S := by
      ext f
      simp only [mem_sdiff, mem_erase]
      constructor
      · rintro ⟨⟨hne, hC⟩, hS⟩
        exact ⟨hC, fun hf => hS ⟨hne, hf⟩⟩
      · rintro ⟨hC, hS⟩
        exact ⟨⟨fun h => hS (h.symm ▸ he), hC⟩, fun hf => hS hf.2⟩
    rw [← prod_sdiff hsub, hdiff]
  have hSum :
      (∑ e ∈ S, ∏ f ∈ C.erase e, B f) = P * ∑ e ∈ S, ∏ f ∈ S.erase e, B f := by
    rw [mul_sum]
    exact sum_congr rfl fun e he => hErase e he
  change (∏ e ∈ C, b e) - (∏ e ∈ C, B e) = _
  rw [← prod_sdiff (f := b) hSC, hOutside, hInside,
    prod_sub_one_of_card_le_two S B hS, hSum]
  have hBase : (∏ f ∈ C, B f) = P * ∏ f ∈ S, B f :=
    (prod_sdiff hSC).symm
  rw [hBase]
  split_ifs <;> dsimp [P] <;> ring

/-- Sum paths through the selected third vertex over the three edges of
a live triangle. Here t is its common centered weight and x, y, z
are the three centered rows restricted to outside vertices. -/
theorem internal_paths_total {V : Type*}
    (outside : Finset V) (x y z : V → ℝ) (t : ℝ) :
    (∑ v ∈ outside,
      ((t * z v * y v + x v * z v * t) +
      (t * y v * z v + x v * y v * t) +
      (t * x v * z v + y v * x v * t))) =
    2 * t * (∑ v ∈ outside, (x v * y v + x v * z v + y v * z v)) := by
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  ring

#print axioms frozen_product_jump
#print axioms internal_paths_total


/-- The internal two-edge source in the conditional drift. The edge masses
are live codegrees, so their sum is three times the live triangle count. -/
theorem averaged_internal_source {E : Type*} (live : Finset E)
    (codegree degreeSum : E → ℝ) (p n Q : ℝ) (hn : n ≠ 0) (hQ : Q ≠ 0)
    (hIncidence : (∑ e ∈ live, codegree e) = 3 * Q) :
    (∑ e ∈ live, codegree e *
      (codegree e - (n - 2) * p^2 - p * (degreeSum e - 2 * (1 - p)) -
        (1 - p)^2)) / Q =
      -(2 - (∑ e ∈ live, codegree e^2) / Q) +
      (p / 2) * (12 - 36 / n - 2 * (∑ e ∈ live, codegree e * degreeSum e) / Q) -
      1 + 6 * p + 18 * p / n - 3 * (n + 1) * p^2 := by
  let K := -(n - 2) * p^2 + 2 * p * (1 - p) - (1 - p)^2
  have perEdge (e : E) :
      codegree e *
        (codegree e - (n - 2) * p^2 - p * (degreeSum e - 2 * (1 - p)) -
          (1 - p)^2) =
        codegree e^2 - p * (codegree e * degreeSum e) + codegree e * K := by
    dsimp [K]
    ring
  simp_rw [perEdge]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hIncidence]
  dsimp [K]
  field_simp [hn, hQ]
  ring

#print axioms averaged_internal_source

end JSP960.NaturalC4
