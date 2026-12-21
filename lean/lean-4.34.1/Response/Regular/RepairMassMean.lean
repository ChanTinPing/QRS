module

public import Response.Regular.RepairFinite
@[expose] public section

open Finset Response.Regular.SelfClass
open scoped Classical
noncomputable section
namespace Response.Regular.Repair

variable {W V Ω : Type} [DecidableEq W] [Fintype V] {U : Finset W} {t : Finset Ω}
    {r : Ω → W → W} (D : SelfClass U t r) (src : W → V) (R : W → W → Prop)

include D in
theorem mass_mean (app : Applicable src R) {w : W → ℝ} (pos : ∀ i, 1 ≤ w i)
    (light : Light src R U w) {B A : ℝ} (hp : 0 < B) (lo : Fintype.card V*B ≤ (U.card:ℝ))
    (top : (∑ i ∈ U, w i) ≤ Fintype.card V * A) :
    (∑ ω ∈ t, mass src R U (r ω)) ≤
      ((Fintype.card V:ℝ) + (Fintype.card V:ℝ)*A*(2+4/B)) * t.card := by
  let L := U.card/4
  have nn := sum_nonneg (s:=U) (fun i _ => zero_le_one.trans (pos i))
  have a := (D.susceptibility src R pos light L (by unfold L; omega)).trans
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_mul top (cap_bound hp lo) (by unfold cap; positivity) (nn.trans top)))
      (Nat.cast_nonneg _))
  refine le_trans (sum_le_sum fun ω hw => ?_) a
  refine sum_le_sum fun x _ => Nat.cast_le.mpr (card_le_card fun v hv => ?_)
  refine Finset.mem_filter.mpr ⟨mem_univ _,?_⟩
  refine (mem_filter.mp hv).2 (fun y =>
    label src R U (r ω) y = label src R U (r ω) x) rfl ?_
  intro i hi active e
  have eq := along src R U (r ω) (D.turn ω hw) hi (D.stays ω hw i hi) active (app.2 _ _ active)
  exact eq.symm.trans e

end Response.Regular.Repair
