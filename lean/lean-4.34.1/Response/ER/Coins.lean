module

public import Response.ER.Law
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
@[expose] public section
open Finset Real
noncomputable section
namespace Response.ER
variable {I : Type} [DecidableEq I]

def coin (s : Finset I) (p : ℝ) (f : Finset I → ℝ) :=
  ∑ t ∈ s.powerset, ((∏ _i ∈ t, p) * ∏ _i ∈ s \ t, (1-p)) * f t

theorem coin_empty (p : ℝ) (f : Finset I → ℝ) : coin ∅ p f = f ∅ := by simp [coin]

theorem coin_insert {s : Finset I} {i : I} (hi : i ∉ s) (p : ℝ) (f : Finset I → ℝ) :
    coin (insert i s) p f = (1-p)*coin s p f + p*coin s p (fun t => f (insert i t)) := by
  unfold coin
  rw [sum_powerset_insert hi,mul_sum,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro t ht
    have hx : i ∉ t := fun h => hi (mem_powerset.mp ht h)
    have he : insert i s \ t = insert i (s \ t) := by ext; simp; grind
    rw [he,prod_insert (by simp [hi])]
    ring
  · apply sum_congr rfl
    intro t ht
    have hx : i ∉ t := fun h => hi (mem_powerset.mp ht h)
    rw [prod_insert hx,insert_sdiff_insert,show s \ insert i t = s \ t by ext; simp; grind]
    ring

theorem coin_le (s : Finset I) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    {f g : Finset I → ℝ} (h : ∀ t, f t ≤ g t) : coin s p f ≤ coin s p g := by
  apply sum_le_sum
  intro t _
  exact mul_le_mul_of_nonneg_left (h t) (mul_nonneg (prod_nonneg fun _ _ => hp.1)
    (prod_nonneg fun _ _ => sub_nonneg.mpr hp.2))

theorem coin_anti (s : Finset I) {p q : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (hpq : p ≤ q)
    {f : Finset I → ℝ} (hf : Antitone f) : coin s q f ≤ coin s p f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [coin_empty]
  | @insert i s hi ih =>
    rw [coin_insert hi,coin_insert hi]
    let g (t : Finset I) := f (insert i t)
    have hg : Antitone g := fun _ _ h => hf (insert_subset_insert i h)
    have hle := coin_le s (p := p) ⟨hp,hpq.trans hq⟩ (f := g) (g := f)
      (fun t => hf (subset_insert i t))
    change (1-q)*coin s q f + q*coin s q g ≤ (1-p)*coin s p f + p*coin s p g
    nlinarith only [mul_le_mul_of_nonneg_left (ih hf) (sub_nonneg.mpr hq),
      mul_le_mul_of_nonneg_left (ih hg) (hp.trans hpq),
      mul_nonneg (sub_nonneg.mpr hpq) (sub_nonneg.mpr hle)]

open scoped Classical in
def good (k : ℕ) {n : ℕ} (s : Edges n) := if proper k s then (1:ℝ) else 0

theorem good_anti (k n : ℕ) : Antitone (good k (n := n)) := by
  classical
  intro s t h
  have hh : proper k t → proper k s := fun ⟨σ,hσ⟩ => ⟨σ,fun e he => hσ e (h he)⟩
  unfold good
  split_ifs <;> grind

theorem color_coin (k n : ℕ) (d : ℝ) :
    colorProb k n d = coin (pairs n) (min 1 (max 0 (d/n))) (good k) := by
  classical
  simp [colorProb,coin,good,weight]

theorem color_anti (k n : ℕ) : Antitone (colorProb k n) := by
  intro d e h
  rw [color_coin,color_coin]
  exact coin_anti _ (le_min zero_le_one (le_max_left _ _)) (min_le_left _ _)
    (by gcongr) (good_anti k n)

end Response.ER
