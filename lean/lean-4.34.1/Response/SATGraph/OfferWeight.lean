module

public import Response.SATGraph.ConditionalOffer
@[expose] public section

/-!
# A common multiplier observed through an attachment

The new-letter test uses the left marginal of the joint posterior.
The multiplier error is paid under its right marginal, without
claiming independence of the two conditional words.
-/
open scoped Classical
open Finset Response.ER Response.ER.Probe Response.ER.Pins
noncomputable section
namespace Response.SATGraph

namespace Offer

variable {U W I : Type} [Fintype U] [Fintype W] [Fintype I]
    (p : Probe.Law U) (q : Probe.Law W) (K : U → W → Probe.Law I)

theorem left_average (f : Probe.Law U → ℝ) :
    avg (law p q K) (fun i => f (push (afterOffer p q K i) Prod.fst)) =
      informed p (left q K) f := by
  rw [informed, ← left_mix]
  apply avg_congr
  intro i hi
  rw [left_post p q K i hi]

theorem right_average (f : Probe.Law W → ℝ) :
    avg (law p q K) (fun i => f (push (afterOffer p q K i) Prod.snd)) =
      informed q (right p K) f := by
  rw [informed, ← right_mix]
  apply avg_congr
  intro i hi
  rw [right_post p q K i hi]

theorem multiplier (f : Probe.Law U → ℝ) (hf : ∀ u, |f u| ≤ 1)
    (g : I → ℝ) (a C δ : ℝ) (j : Probe.Law W → ℝ)
    (hg : ∀ i, |g i - a| ≤ C * (δ + j (push (afterOffer p q K i) Prod.snd))) :
    |avg (law p q K) (fun i => f (push (afterOffer p q K i) Prod.fst) * g i) -
      informed p (left q K) f * a| ≤ C * (δ + informed q (right p K) j) := by
  rw [← left_average,← right_average]
  let v := fun i => f (push (afterOffer p q K i) Prod.fst)
  have hm : avg (law p q K) v * a = avg (law p q K) (fun i => v i*a) := by
    simp only [avg,sum_mul,mul_assoc]
  rw [hm]
  refine (abs_avg_sub _ _ _).trans ?_
  refine (Probe.mono _ (g:=fun i => C * (δ + j (push (afterOffer p q K i) Prod.snd))) ?_).trans_eq ?_
  · intro i
    change |v i * g i - v i * a| ≤ _
    rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf _)).trans (hg i)
  · rw [Probe.scale,Probe.add,avg_const]

end Offer

end Response.SATGraph
