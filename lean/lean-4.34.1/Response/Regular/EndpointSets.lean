module

public import Response.Regular.EndpointBlock
public import Response.Regular.BareLaw
@[expose] public section

open Real
noncomputable section
namespace Response.Regular
variable {C : Type*} [Fintype C] [DecidableEq C] {p : ℝ}

theorem endpoint_sets (hp : 1-p ≠ 0) (hq : q p (Fintype.card C) ≠ 0)
    (T : Labels C → Labels C → ℝ) (a : Labels C) (d : ℕ) {M : ℝ} (hm : 1 ≤ M)
    (np : ∀ b, 0 ≤ bareInput p T a 1 b)
    (scale : 0 ≤ pinScale p d a ∧ pinScale p d a ≤ 512*(Fintype.card C:ℝ)^(pairDegree a))
    (cap : ∀ I ∈ starSets a.1, ∀ J ∈ starSets a.2,
      ((d+1:ℕ):ℝ)*pinActive p T a 1 I J ≤ ((I.card+J.card:ℕ):ℝ)*M) :
    starPath (centres (d:=d)) wordPorts (pairedLaw p) T a 1 ≤
      512*(Fintype.card C:ℝ)^(pairDegree a) *
      ∑ I ∈ starSets a.1, ∑ J ∈ starSets a.2,
        (2*M*exp 1)^(I.card+J.card) *
          exp (-((d+1:ℕ):ℝ)*(1-avoidPair Prod.fst Prod.snd (bareInput p T a 1) I J)) := by
  let R := starRule (Fin (d+1)) a.1
  let S := starRule (Fin (d+1)) a.2
  let f := starInput p T a 1
  let m := fun u v => ∏ i, siteSum R S Prod.fst Prod.snd (fun _ => f) u v i
  have u : 0 ≤ M := by linarith
  rw [star_pin_moment hp hq]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ scale.1)
    (mul_le_mul_of_nonneg_right scale.2 (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => by positivity))
  unfold pinMoment
  refine (paired_pin_expansion R S Prod.fst Prod.snd (fun _ => f)).trans_le ?_
  refine le_trans ?_ ((selection_sum (covers_star (d+1) a.1) (covers_star (d+1) a.2) m).trans ?_)
  · exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => le_abs_self _
  refine Finset.sum_le_sum fun I i => Finset.sum_le_sum fun J j => ?_
  have e := endpoint_block (starView (d+1) a.1) (starView (d+1) a.2) I J Prod.fst Prod.snd f hm
  rw [Fintype.card_fin] at e
  rw [← bare_avoid T a np I J]
  exact e (cap I i J j)

end Response.Regular
