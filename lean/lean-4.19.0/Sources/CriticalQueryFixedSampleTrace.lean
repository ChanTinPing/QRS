module

public import CriticalQueryFixedSample
@[expose] public section

/-!
# The actual adaptive fixed-size query law

An eager experiment begins with a uniform retained set. It checks each batch
transcript against that set and realizes a restart by a uniform choice among
its unseen retained points. A lazy experiment never sees the retained set:
it uses the exact batch answer mass and forces an unseen label at a restart.
The joint probability of an arbitrary transcript and terminal residual
observable is the same. Thus deterministic adaptive batch selectors can use
this statement one transcript at a time.
-/
namespace JSP960.CriticalQuery.FixedSample
open Finset
variable {V : Type*} [DecidableEq V]

theorem sum_fiber_removed (U B H : Finset V) (k : ℕ)
    (hBU : B ⊆ U) (hHB : H ⊆ B) (hkH : H.card ≤ k)
    (f : Finset V → ℝ) :
    ∑ S ∈ fiber U B H k, f (S \ B) =
    ∑ T ∈ (U \ B).powersetCard (k-H.card), f T := by
  refine sum_bij (fun S _ => S \ B) (fun _ hS => fiber_remove hS) ?_ ?_ ?_
  · intro S hS T hT h
    change S \ B = T \ B at h
    rw [← remove_insert hS, ← remove_insert hT, h]
  · intro T hT
    exact ⟨T ∪ H, fiber_insert hBU hHB hkH hT, insert_remove hHB hT⟩
  · intros
    rfl

/-- Retained-set expectation conditional only on its uniform size-k slice. -/
noncomputable def sliceMean (U : Finset V) (k : ℕ) (f : Finset V → ℝ) : ℝ :=
  (∑ S ∈ U.powersetCard k, f S) / (U.powersetCard k).card

theorem sliceMean_batch (U B H : Finset V) (k : ℕ)
    (hBU : B ⊆ U) (hHB : H ⊆ B) (hkH : H.card ≤ k) (hkU : k ≤ U.card)
    (hkR : k - H.card ≤ (U \ B).card) (f : Finset V → ℝ) :
    sliceMean U k (fun S => if S ∩ B = H then f (S \ B) else 0) =
      (((U \ B).powersetCard (k - H.card)).card : ℝ) / (U.powersetCard k).card *
       sliceMean (U \ B) (k - H.card) f := by
  have xpos : 0 < (U.powersetCard k).card := by
    rw [card_powersetCard]; exact Nat.choose_pos hkU
  have ypos : 0 < ((U \ B).powersetCard (k - H.card)).card := by
    rw [card_powersetCard]; exact Nat.choose_pos hkR
  unfold sliceMean
  rw [← sum_filter, ← fiber, sum_fiber_removed U B H k hBU hHB hkH]
  have hY : (((U \ B).powersetCard (k - H.card)).card : ℝ) ≠ 0 := by exact_mod_cast ypos.ne'
  let x : ℝ := (U.powersetCard k).card
  let y : ℝ := ((U \ B).powersetCard (k - H.card)).card
  let t := ∑ T ∈ (U \ B).powersetCard (k - H.card), f T
  change t / x = y / x * (t / y)
  have hx : x ≠ 0 := by
    dsimp [x]
    exact_mod_cast xpos.ne'
  have hy : y ≠ 0 := hY
  field_simp [hx, hy]; ring

theorem sliceMean_restart (U : Finset V) (x : V) (k : ℕ)
    (hx : x ∈ U) (hk : k ≤ (U.erase x).card) (f : Finset V → ℝ) :
    sliceMean U (k + 1)
      (fun S => if x ∈ S then (1 / (S.card : ℝ)) * f (S.erase x) else 0) =
      (1 / (U.card : ℝ)) * sliceMean (U.erase x) k f := by
  have hUU : U \ {x} = U.erase x := by ext y; simp [and_comm]
  have hpos : 0 < ((U.erase x).powersetCard k).card := by
    rw [card_powersetCard]; exact Nat.choose_pos hk
  obtain ⟨T, hT⟩ := card_pos.mp hpos
  have hatom := (force_root_atom U x T k hx hT).2
  have hcongr : ∀ S ∈ U.powersetCard (k+1),
      (if x ∈ S then (1 / (S.card : ℝ)) * f (S.erase x) else 0) =
        if S ∩ {x} = {x} then (1 / ((k : ℝ) + 1)) * f (S \ {x}) else 0 := by
    intro S hS
    have hh : S ∩ {x} = {x} ↔ x ∈ S := by
      constructor
      · intro h
        have hm : x ∈ S ∩ {x} := by rw [h]; exact mem_singleton_self x
        exact (mem_inter.mp hm).1
      · intro h
        exact inter_eq_right.mpr (singleton_subset_iff.mpr h)
    have hS' : S \ {x} = S.erase x := by ext y; simp [and_comm]
    simp only [hh, hS', (mem_powersetCard.mp hS).2, Nat.cast_add, Nat.cast_one]
  unfold sliceMean
  rw [sum_congr rfl hcongr, ← sum_filter, ← fiber,
    sum_fiber_removed U {x} {x} (k+1) (singleton_subset_iff.mpr hx)
      (Subset.rfl) (by simp) (fun T => (1 / ((k : ℝ) + 1)) * f T),
    card_singleton, Nat.add_sub_cancel, hUU, ← mul_sum]
  let t := ∑ T ∈ (U.erase x).powersetCard k, f T
  calc
    _ = (1 / ((U.powersetCard (k+1)).card * ((k : ℝ)+1))) * t := by
      change (1 / ((k : ℝ)+1) * t) / (U.powersetCard (k+1)).card = _
      simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
      ring
    _ = _ := by rw [hatom]; simp only [div_eq_mul_inv, mul_inv_rev, one_mul]; dsimp [t]; ring

/-- A batch answer lists its positive labels; a restart observes just one
retained root. A deterministic exploration policy selects each batch from its
previous observations; that introduces no additional path likelihood. -/
inductive Observation (V : Type*)
  | batch (queried retained : Finset V)
  | restart (root : V)

open Observation

def feasible : Finset V → ℕ → List (Observation V) → Prop
  | U, k, [] => k ≤ U.card
  | U, k, batch B H :: zs =>
      B ⊆ U ∧ H ⊆ B ∧ H.card ≤ k ∧ k ≤ U.card ∧
        k - H.card ≤ (U \ B).card ∧ feasible (U \ B) (k - H.card) zs
  | U, k+1, restart x :: zs =>
      x ∈ U ∧ k ≤ (U.erase x).card ∧ feasible (U.erase x) k zs
  | _, 0, restart _ :: _ => False

noncomputable def eagerWeight (f : Finset V → ℝ) :
    List (Observation V) → Finset V → ℝ
  | [], S => f S
  | batch B H :: zs, S => if S ∩ B = H then eagerWeight f zs (S \ B) else 0
  | restart x :: zs, S =>
      if x ∈ S then (1 / (S.card : ℝ)) * eagerWeight f zs (S.erase x) else 0

noncomputable def lazyWeight (f : Finset V → ℝ) :
    Finset V → ℕ → List (Observation V) → ℝ
  | U, k, [] => sliceMean U k f
  | U, k, batch B H :: zs =>
      (((U \ B).powersetCard (k - H.card)).card : ℝ) / (U.powersetCard k).card *
        lazyWeight f (U \ B) (k - H.card) zs
  | U, k+1, restart x :: zs =>
      (1 / (U.card : ℝ)) * lazyWeight f (U.erase x) k zs
  | _, 0, restart _ :: _ => 0

/-- Identity of all joint transcript/residual atoms (and any real observable
on the residual slice), not just equality of single-step means. -/
theorem eager_eq_lazy (f : Finset V → ℝ) (U : Finset V) (k : ℕ)
    (zs : List (Observation V)) (hz : feasible U k zs) :
    sliceMean U k (eagerWeight f zs) = lazyWeight f U k zs := by
  induction zs generalizing U k with
  | nil => simp only [eagerWeight, lazyWeight]
  | cons z zs ih =>
    cases z with
    | batch B H =>
      simp only [feasible] at hz
      rcases hz with ⟨hBU,hHB,hkH,hkU,hkR,hr⟩
      simp only [eagerWeight, lazyWeight]
      rw [sliceMean_batch U B H k hBU hHB hkH hkU hkR, ih (U \ B) _ hr]
    | restart x =>
      cases k with
      | zero => simp [feasible] at hz
      | succ k =>
        simp only [feasible] at hz
        rcases hz with ⟨hx,hk,hr⟩
        simp only [eagerWeight, lazyWeight]
        rw [sliceMean_restart U x k hx hk, ih (U.erase x) k hr]

#print axioms sliceMean_batch
#print axioms sliceMean_restart
#print axioms eager_eq_lazy
end JSP960.CriticalQuery.FixedSample

