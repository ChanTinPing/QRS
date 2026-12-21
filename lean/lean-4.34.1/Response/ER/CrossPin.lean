module

public import Response.ER.ReplicaVariance
@[expose] public section
open Finset
noncomputable section
namespace Response.ER.Pins
open Probe (avg)
variable {W I : Type} [Fintype W] [Fintype I]
variable (μ : Probe.Law I) (p : Probe.Law W) (x y : I → Query W)

theorem off (h : ∀ i w, (x i).bit w + (y i).bit w ≤ 1) :
    4 * center μ p x y ≤ avg μ (fun i => prob p (x i)) + avg μ (fun i => prob p (y i)) := by
  rw [center,← Probe.scale,← Probe.add]
  apply Probe.mono
  intro i
  have he : prob p (x i) + prob p (y i) ≤ 1 := by
    unfold prob
    rw [← Probe.add]
    exact (Probe.mono p (g := fun _ => 1) (h i)).trans_eq (Probe.avg_const _ _)
  have hn := add_nonneg (mem p (x i)).1 (mem p (y i)).1
  nlinarith [sq_nonneg (prob p (x i) - prob p (y i))]

theorem diagonal : center μ p x x = energy μ x p := by simp only [center,energy,sq]

variable {C : Type}
theorem dichotomy (q : C → I → Query W) (h : ∀ a b, b ≠ a → ∀ i w,
    (q a i).bit w + (q b i).bit w ≤ 1) (M : C → C → ℝ) {u r s e : ℝ}
    (hb : ∀ a, avg μ (fun i => prob p (q a i)) ≤ u)
    (hr : u/2+e < r) (he : ∀ a b, |M a b - center μ p (q a) (q b)| ≤ e)
    (hm : (∀ a b, M a b ≤ s) ∨ (∀ a, ∃ b, r ≤ M a b)) :
    (∀ a, energy μ (q a) p ≤ s+e) ∨ (∀ a, r-e ≤ energy μ (q a) p) := by
  rcases hm with hl|hh
  · left
    intro a
    rw [← diagonal]
    linarith [(abs_le.mp (he a a)).1,hl a a]
  right
  intro a
  obtain ⟨b,hb'⟩ := hh a
  by_cases ha : b = a
  · subst b
    rw [← diagonal]
    linarith [(abs_le.mp (he a a)).2]
  linarith [(abs_le.mp (he a b)).2,off μ p (q a) (q b) (h a b ha),hb a,hb b]
end Response.ER.Pins
