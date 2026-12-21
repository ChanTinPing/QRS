module

public import SATEnergyBridge
@[expose] public section

/-!
# Clause-local timing reduction and the actual finite tie ledger

The timing result uses only the finite cavity/full-view interface: earlier
positions keep their cavity bit, and a false penultimate bit sends the last
position its satisfying request. It does not produce those two properties
from a random locally convergent graph. The tie cost is on the same joint
clock law; it does not assert that individual endpoint clocks are independent.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Response.ER

variable {R : Type} [LinearOrder R]

theorem clock_satisfied (s : Finset (Fin 3)) (hsize : 2 ≤ s.card)
    (time : Fin 3 → R) (cavity full : Fin 3 → Bool)
    (hunique : Set.InjOn time (s : Set (Fin 3)))
    (hearly : ∀ i ∈ s, (∃ j ∈ s, time i < time j) → full i = cavity i)
    (hhelp : ∀ i ∈ s, ∀ j ∈ s, time i < time j →
      (∀ k ∈ s, k ≠ j → time k ≤ time i) →
      (∀ k ∈ s, k ≠ j → cavity k = false) → full j = true) :
    ∃ i ∈ s, full i = true := by
  obtain ⟨last, hlast, hmax⟩ := Finset.exists_max_image s time
    (Finset.card_pos.mp (by omega))
  have ht : ∀ i ∈ s, i ≠ last → time i < time last := by
    intro i hi hne
    exact lt_of_le_of_ne (hmax i hi) (fun e => hne (hunique hi hlast e))
  by_cases h : ∃ i ∈ s.erase last, cavity i = true
  · obtain ⟨i, hi, htrue⟩ := h
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hi
    exact ⟨i, hm, (hearly i hm ⟨last, hlast, ht i hm hne⟩).trans htrue⟩
  · have hrest : (s.erase last).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hlast]
      omega)
    obtain ⟨helper, hh, hpen⟩ := Finset.exists_max_image (s.erase last) time hrest
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hh
    refine ⟨last, hlast, hhelp helper hm last hlast (ht helper hm hne) ?_ ?_⟩
    · exact fun k hk hkl => hpen k (Finset.mem_erase.mpr ⟨hkl,hk⟩)
    · intro k hk hkl
      cases he : cavity k with
      | false => rfl
      | true => exact (h ⟨k, Finset.mem_erase.mpr ⟨hkl,hk⟩, he⟩).elim

def tiePairs (s : Finset (Fin 3)) (time : Fin 3 → R) : Finset (Fin 3 × Fin 3) :=
  (s ×ˢ s).filter fun ij => ij.1 < ij.2 ∧ time ij.1 = time ij.2

theorem clock_miss_le_ties (s : Finset (Fin 3)) (hsize : 2 ≤ s.card)
    (time : Fin 3 → R) (cavity full : Fin 3 → Bool)
    (hearly : ∀ i ∈ s, (∃ j ∈ s, time i < time j) → full i = cavity i)
    (hhelp : ∀ i ∈ s, ∀ j ∈ s, time i < time j →
      (∀ k ∈ s, k ≠ j → time k ≤ time i) →
      (∀ k ∈ s, k ≠ j → cavity k = false) → full j = true) :
    (if ∃ i ∈ s, full i = true then 0 else 1 : ℕ) ≤ (tiePairs s time).card := by
  by_cases h : ∃ i ∈ s, full i = true
  · simp [h]
  simp only [h, ite_false, Finset.one_le_card]
  by_contra he
  apply h (clock_satisfied s hsize time cavity full ?_ hearly hhelp)
  intro i hi j hj hij
  rcases lt_trichotomy i j with hil | rfl | hjl
  · exact (he ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,hil,hij⟩⟩).elim
  · rfl
  · exact (he ⟨(j,i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hj,hi⟩,hjl,hij.symm⟩⟩).elim

/-- Testing-clause requests arriving strictly before the target's own
cavity time. The helper supplies a falsifying request; every other soft
port is already false. A never-adopted time can be represented by a greatest
clock value. -/
def rescueBefore (s : Finset (Fin 3)) (time : Fin 3 → R)
    (cavity asksFalse : Fin 3 → Bool) (j : Fin 3) : Prop :=
  ∃ i ∈ s, time i < time j ∧ asksFalse i = true ∧
    ∀ k ∈ s, k ≠ i → k ≠ j → time k < time i ∧ cavity k = false

def filledBit (s : Finset (Fin 3)) (time : Fin 3 → R)
    (cavity asksFalse : Fin 3 → Bool) (j : Fin 3) : Bool :=
  if rescueBefore s time cavity asksFalse j then true else cavity j

theorem filled_earlier (s : Finset (Fin 3)) (time : Fin 3 → R)
    (cavity asksFalse : Fin 3 → Bool) (j : Fin 3)
    (later : ∃ k ∈ s, time j < time k) :
    filledBit s time cavity asksFalse j = cavity j := by
  have hn : ¬ rescueBefore s time cavity asksFalse j := by
    rintro ⟨i, _, hbefore, _, hold⟩
    obtain ⟨k, hk, hafter⟩ := later
    have hki : k ≠ i := fun e => lt_asymm hbefore (by simpa only [e] using hafter)
    have hkj : k ≠ j := fun e => lt_irrefl (time j) (by simpa only [e] using hafter)
    exact lt_asymm ((hold k hk hki hkj).1) (hbefore.trans hafter)
  simp [filledBit,hn]

theorem filled_satisfies (s : Finset (Fin 3)) (hsize : 2 ≤ s.card)
    (time : Fin 3 → R) (cavity asksFalse : Fin 3 → Bool)
    (hunique : Set.InjOn time (s : Set (Fin 3)))
    (hfalse : ∀ i ∈ s, cavity i = false → asksFalse i = true) :
    ∃ i ∈ s, filledBit s time cavity asksFalse i = true := by
  apply clock_satisfied s hsize time cavity (filledBit s time cavity asksFalse) hunique
  · exact fun i _ hi => filled_earlier s time cavity asksFalse i hi
  · intro i hi j hj hij hmax hbad
    have hn : i ≠ j := fun e => lt_irrefl (time j) (by simpa only [e] using hij)
    have hres : rescueBefore s time cavity asksFalse j := by
      refine ⟨i,hi,hij,hfalse i hi (hbad i hi hn),?_⟩
      intro k hk hki hkj
      exact ⟨lt_of_le_of_ne (hmax k hk hkj) (fun e => hki (hunique hk hi e)), hbad k hk hkj⟩
    simp [filledBit,hres]


section Joint
variable {X T : Type} [Fintype X] [Fintype T]

def tieMass (q : Probe.Law X) (left right : X → Option T) (t : Option T) : ℝ :=
  Probe.avg q (fun x => if left x = t ∧ right x = t then 1 else 0)

/-- An actual tie is the sum of the joint masses for equal finite clocks and
the single distinguished never-adopted clock. -/
theorem avg_tie_split (q : Probe.Law X) (left right : X → Option T) :
    Probe.avg q (fun x => if left x = right x then 1 else 0) =
      (∑ t : T, tieMass q left right (some t)) + tieMass q left right none := by
  classical
  have h (x : X) : (if left x = right x then 1 else 0 : ℝ) =
      ∑ t : Option T, (if left x = t ∧ right x = t then 1 else 0 : ℝ) := by
    by_cases e : left x = right x
    · simp [← e, eq_comm]
    · simp only [e, ite_false]
      symm
      exact Finset.sum_eq_zero fun t _ => by
        have hne : ¬ (left x = t ∧ right x = t) := fun he => e (he.1.trans he.2.symm)
        simp [hne]
  rw [show (fun x => (if left x = right x then 1 else 0 : ℝ)) = _ from funext h,
    Probe.avg_sum, Fintype.sum_option]
  simp [tieMass, add_comm]

/-- The finite form of the weighted tie bill: use genuine joint masses
for each pair of clocks, not an inferred product formula. -/
theorem avg_tie_le_budget (q : Probe.Law X) (left right : X → Option T)
    (u v : T → ℝ) {δ C tail : ℝ}
    (hδ : 0 ≤ δ) (hu : ∀ t, 0 ≤ u t) (hv : ∀ t, v t ≤ δ)
    (hjoint : ∀ t : T, tieMass q left right (some t) ≤ u t * v t)
    (hpaid : ∑ t : T, u t ≤ C) (hinfty : tieMass q left right none ≤ tail) :
    Probe.avg q (fun x => if left x = right x then 1 else 0) ≤ δ * C + tail := by
  rw [avg_tie_split]
  apply add_le_add _ hinfty
  calc
    (∑ t : T, tieMass q left right (some t)) ≤ ∑ t : T, u t * v t :=
      Finset.sum_le_sum fun t _ => hjoint t
    _ ≤ ∑ t : T, δ * u t := Finset.sum_le_sum fun t _ => by
      rw [mul_comm δ]
      exact mul_le_mul_of_nonneg_left (hv t) (hu t)
    _ = δ * ∑ t : T, u t := (Finset.mul_sum ..).symm
    _ ≤ δ * C := mul_le_mul_of_nonneg_left hpaid hδ

end Joint

#print axioms clock_satisfied
#print axioms clock_miss_le_ties
#print axioms filled_earlier
#print axioms filled_satisfies
#print axioms avg_tie_split
#print axioms avg_tie_le_budget
end Response.SATModel.EnergyBridge
