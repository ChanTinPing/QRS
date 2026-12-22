module

public import Response.ER.Law
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
@[expose] public section

/-! Reconcile the missing-colour recursion with (1.9) of
Ayre, Coja-Oghlan and Greenhill, for every finite list of inputs. -/
noncomputable section
open Finset
namespace Response.ER
variable {k : ℕ}

def missed (A s : State k) : ℝ := if A ⊆ s then 1 else 0

theorem erase_sum (A s : State k) :
    (∑ c : Fin k, missed A (s.erase c)) = (k - (A.card:ℝ)) * missed A s := by
  by_cases h : A ⊆ s
  · have eq (c : Fin k) : missed A (s.erase c) =
        1 - (if c ∈ A then (1:ℝ) else 0) := by
      by_cases hc : c ∈ A <;> simp [missed, subset_erase, h, hc]
    simp only [eq,sum_sub_distrib,sum_boole,filter_mem_eq_inter]
    simp [missed,h]
  · simp [missed,subset_erase,h]

theorem eval_scale (us : List ℝ) (a : ℝ) (f : State k → ℝ) :
    eval us (fun s => a * f s) = a * eval us f := by
  simpa using linear us a 0 f f

def avoiding (k r : ℕ) (us : List ℝ) : ℝ :=
  (us.map (fun u => 1 - r * (1-u) / (k:ℝ))).prod

theorem all_missed (hk : 2 ≤ k) (us : List ℝ) (A : State k) :
    eval us (missed A) = avoiding k A.card us := by
  induction us with
  | nil => simp [eval,missed,avoiding]
  | cons u us ih =>
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have eq : step u (missed A) =
        fun s => (1 - A.card * (1-u) / (k:ℝ)) * missed A s := by
      funext s
      rw [step, erase_sum]
      field_simp
      ring
    rw [eval,eq,eval_scale,ih]
    simp [avoiding]

theorem sum_eval {ι : Type} (hk : 2 ≤ k) (us : List ℝ) (t : Finset ι) (f : ι → State k → ℝ) :
    eval us (fun s => ∑ i ∈ t, f i s) = ∑ i ∈ t, eval us (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [normalize hk]
  | @insert i t hi ih =>
    simp only [sum_insert hi]
    simpa [ih] using linear us 1 1 (f i) (fun s => ∑ j ∈ t, f j s)

theorem no_missing (s : State k) :
    1 - live s = ∑ A ∈ (univ : State k).powerset, (-1:ℝ)^A.card * missed A s := by
  rw [← sum_subset (powerset_mono.mpr (subset_univ s)) (by
    intro x _ hx
    simp [missed,show ¬ x ⊆ s from fun h => hx (mem_powerset.mpr h)])]
  have h := prod_add (fun _ : Fin k => (-1:ℝ)) (fun _ => (1:ℝ)) s
  simp only [prod_const,one_pow,mul_one,neg_add_cancel] at h
  calc
    _ = (0:ℝ)^s.card := by
      by_cases he : s.card = 0 <;> simp [live,he]
    _ = _ := by
      rw [h]
      apply sum_congr rfl
      intro A ha
      simp [missed, mem_powerset.mp ha]

def acgVertex (k : ℕ) (us : List ℝ) :=
  ∑ i ∈ range k, (-1:ℝ)^i * (k.choose (i+1) : ℝ) * avoiding k (i+1) us

theorem inclusion_exclusion (hk : 2 ≤ k) (us : List ℝ) :
    Z k us = acgVertex k us := by
  have e : 1 - Z k us =
      ∑ A ∈ (univ : State k).powerset, (-1:ℝ)^A.card * avoiding k A.card us := by
    have p := linear us 1 (-1) (fun _ : State k => 1) live
    simp only [normalize hk, one_mul,neg_one_mul,← sub_eq_add_neg] at p
    unfold Z
    rw [← p]
    simp_rw [no_missing]
    rw [sum_eval hk us _ (fun A s => (-1:ℝ)^A.card * missed A s)]
    simp_rw [eval_scale,all_missed hk]
  let b := fun r : ℕ => (-1:ℝ)^r * avoiding k r us
  have t : 1 - Z k us = ∑ r ∈ range (k+1), (k.choose r : ℝ) * b r := by
    rw [e,sum_powerset]
    simp only [card_univ,Fintype.card_fin]
    apply sum_congr rfl
    intro r _
    calc
      _ = ∑ _A ∈ powersetCard r (univ : State k), b r := by
        apply sum_congr rfl
        intro A ha
        rw [(mem_powersetCard.mp ha).2]
      _ = _ := by simp [card_powersetCard]
  rw [sum_range_succ'] at t
  have bz : b 0 = 1 := by simp [b,avoiding]
  have hs : (∑ r ∈ range k, (k.choose (r+1) : ℝ) * b (r+1)) = -acgVertex k us := by
    unfold acgVertex
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro r _
    unfold b
    rw [pow_succ]
    ring
  rw [hs,bz,Nat.choose_zero_right] at t
  push_cast at t
  linarith
end Response.ER
