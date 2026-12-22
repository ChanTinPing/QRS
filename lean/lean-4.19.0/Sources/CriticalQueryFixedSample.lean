module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
@[expose] public section

/-!
# Exact finite fixed-size exploration kernels

Membership queries reveal a subset of a prescribed batch. Their posterior is
again a uniform fixed-size slice; restarting at a uniformly selected retained
vertex is instead equivalent to forcing a uniform unqueried label to be in
the slice. These are exact finite laws, not Poisson or asymptotic assumptions.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
variable {V : Type*} [DecidableEq V]

/-- Outcomes of a uniform size-k sample from U with observed trace H on B. -/
def fiber (U B H : Finset V) (k : ℕ) : Finset (Finset V) :=
  (U.powersetCard k).filter (fun S => S ∩ B = H)

theorem mem_fiber {U B H S : Finset V} {k : ℕ} :
    S ∈ fiber U B H k ↔ S ⊆ U ∧ S.card = k ∧ S ∩ B = H := by
  simp [fiber, and_assoc]

theorem fiber_remove {U B H S : Finset V} {k : ℕ}
    (hS : S ∈ fiber U B H k) :
    S \ B ∈ (U \ B).powersetCard (k - H.card) := by
  obtain ⟨hSU, hk, hH⟩ := mem_fiber.mp hS
  have hsplit := card_union_of_disjoint (disjoint_sdiff_inter S B)
  rw [sdiff_union_inter, hk, hH] at hsplit
  apply mem_powersetCard.mpr
  constructor
  · intro x hx
    obtain ⟨hx', hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hSU hx', hn⟩
  · omega

theorem fiber_insert {U B H T : Finset V} {k : ℕ}
    (hBU : B ⊆ U) (hHB : H ⊆ B) (hkH : H.card ≤ k)
    (hT : T ∈ (U \ B).powersetCard (k - H.card)) :
    T ∪ H ∈ fiber U B H k := by
  obtain ⟨hTU,hTcard⟩ := mem_powersetCard.mp hT
  apply mem_fiber.mpr
  have hd : Disjoint T H := by
    apply disjoint_left.mpr
    intro x hx hx'
    exact (mem_sdiff.mp (hTU hx)).2 (hHB hx')
  refine ⟨union_subset (hTU.trans sdiff_subset) (hHB.trans hBU), ?_, ?_⟩
  · rw [card_union_of_disjoint hd, hTcard]
    exact Nat.sub_add_cancel hkH
  · ext x
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hx | hx, hb⟩
      · exact ((mem_sdiff.mp (hTU hx)).2 hb).elim
      · exact hx
    · intro hx
      exact ⟨Or.inr hx, hHB hx⟩

theorem remove_insert {U B H S : Finset V} {k : ℕ}
    (hS : S ∈ fiber U B H k) : (S \ B) ∪ H = S := by
  rw [← (mem_fiber.mp hS).2.2, sdiff_union_inter]

theorem insert_remove {U B H T : Finset V} {k : ℕ}
    (hHB : H ⊆ B) (hT : T ∈ (U \ B).powersetCard k) :
    (T ∪ H) \ B = T := by
  have hTU := (mem_powersetCard.mp hT).1
  ext x
  simp only [mem_sdiff, mem_union]
  constructor
  · rintro ⟨hx | hx, hn⟩
    · exact hx
    · exact (hn (hHB hx)).elim
  · intro hx
    exact ⟨Or.inl hx, (mem_sdiff.mp (hTU hx)).2⟩

/-- Removing the batch is a literal bijection on compatible samples. -/
def fiberEquiv (U B H : Finset V) (k : ℕ)
    (hBU : B ⊆ U) (hHB : H ⊆ B) (hkH : H.card ≤ k) :
    {S // S ∈ fiber U B H k} ≃ {T // T ∈ (U \ B).powersetCard (k - H.card)} where
  toFun S := ⟨S.1 \ B, fiber_remove S.2⟩
  invFun T := ⟨T.1 ∪ H, fiber_insert hBU hHB hkH T.2⟩
  left_inv S := Subtype.ext (remove_insert S.2)
  right_inv T := Subtype.ext (insert_remove hHB T.2)

theorem card_fiber (U B H : Finset V) (k : ℕ)
    (hBU : B ⊆ U) (hHB : H ⊆ B) (hkH : H.card ≤ k) :
    (fiber U B H k).card = (U \ B).card.choose (k - H.card) := by
  have h := Fintype.card_congr (fiberEquiv U B H k hBU hHB hkH)
  simpa only [Fintype.card_coe, card_powersetCard] using h

/-- Atom mass of any specified batch answer in the uniform fixed-size draw. -/
theorem batch_answer_mass (U B H : Finset V) (k : ℕ)
    (hBU : B ⊆ U) (hHB : H ⊆ B) (hkH : H.card ≤ k) :
    ((fiber U B H k).card : ℝ) / (U.powersetCard k).card =
      ((U \ B).card.choose (k - H.card) : ℝ) / U.card.choose k := by
  rw [card_fiber U B H k hBU hHB hkH, card_powersetCard]

/-- Number of samples producing h positive answers, summing all labeled
answers of size h. In particular this is the numerator of the actual
hypergeometric offspring kernel when B is the fresh host-neighbor batch. -/
theorem card_batch_count (U B : Finset V) (k h : ℕ)
    (hBU : B ⊆ U) (hh : h ≤ k) :
    ((U.powersetCard k).filter (fun S => (S ∩ B).card = h)).card =
      B.card.choose h * (U \ B).card.choose (k - h) := by
  classical
  let X := (U.powersetCard k).filter (fun S => (S ∩ B).card = h)
  let Y := (B.powersetCard h) ×ˢ ((U \ B).powersetCard (k - h))
  have hcard : X.card = Y.card := by
    apply card_bij' (fun S _ => (S ∩ B,S \ B)) (fun z _ => z.2 ∪ z.1)
    · intro S hS
      have hx := mem_filter.mp hS
      have hSfib : S ∈ fiber U B (S ∩ B) k :=
        mem_fiber.mpr ⟨(mem_powersetCard.mp hx.1).1, (mem_powersetCard.mp hx.1).2, rfl⟩
      apply mem_product.mpr
      exact ⟨mem_powersetCard.mpr ⟨inter_subset_right, hx.2⟩,
        by simpa only [hx.2] using fiber_remove hSfib⟩
    · intro z hz
      obtain ⟨hL,hR⟩ := mem_product.mp hz
      obtain ⟨hzB,hzCard⟩ := mem_powersetCard.mp hL
      have hR' : z.2 ∈ (U \ B).powersetCard (k - z.1.card) := by simpa only [hzCard]
      have h := mem_fiber.mp
        (fiber_insert hBU hzB (by simpa only [hzCard] using hh) hR')
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨h.1,h.2.1⟩, by rw [h.2.2,hzCard]⟩
    · intro S _
      exact sdiff_union_inter S B
    · intro z hz
      obtain ⟨hL,hR⟩ := mem_product.mp hz
      obtain ⟨hzB,hzCard⟩ := mem_powersetCard.mp hL
      have hR' : z.2 ∈ (U \ B).powersetCard (k - z.1.card) := by simpa only [hzCard]
      exact Prod.ext (mem_fiber.mp (fiber_insert hBU hzB
        (by simpa only [hzCard] using hh) hR')).2.2 (insert_remove hzB hR)
  change X.card = _
  rw [hcard]
  simp [Y, card_powersetCard]

/-- For positive quota, selecting a uniform root from the realized sample
is identical on each supported (root,remainder) atom to selecting a uniform
unseen label and then sampling the residual quota from the remaining labels. -/
theorem force_root_atom (U : Finset V) (x : V) (T : Finset V) (k : ℕ)
    (hx : x ∈ U) (hT : T ∈ (U.erase x).powersetCard k) :
    (insert x T ∈ U.powersetCard (k + 1)) ∧
    (1 : ℝ) / ((U.powersetCard (k + 1)).card * (k + 1)) =
      1 / (U.card * ((U.erase x).powersetCard k).card) := by
  obtain ⟨hTU,hTk⟩ := mem_powersetCard.mp hT
  have hxnot : x ∉ T := fun h => (notMem_erase x U) (hTU h)
  constructor
  · exact mem_powersetCard.mpr
      ⟨insert_subset_iff.mpr ⟨hx,hTU.trans (erase_subset _ _)⟩,
        by rw [card_insert_of_notMem hxnot,hTk]⟩
  · have hUc : (U.erase x).card + 1 = U.card := card_erase_add_one hx
    have he : ((U.powersetCard (k + 1)).card * (k + 1)) =
        U.card * ((U.erase x).powersetCard k).card := by
      simp only [card_powersetCard]
      rw [← hUc]
      exact (Nat.add_one_mul_choose_eq (U.erase x).card k).symm
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using
      congrArg (fun m : ℕ => (1 : ℝ) / (m : ℝ)) he

#print axioms fiberEquiv
#print axioms card_batch_count
#print axioms force_root_atom
end JSP960.CriticalQuery.FixedSample

