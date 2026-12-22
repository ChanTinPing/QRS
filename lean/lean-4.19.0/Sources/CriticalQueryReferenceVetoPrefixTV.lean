module

public import CriticalQueryReferenceVetoTraceTilt
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
open scoped BigOperators
noncomputable section
variable {V State β : Type*} [Fintype V] [DecidableEq V] [DecidableEq β]

theorem reference_push_tv_any_target {α γ : Type*} [Fintype α] [DecidableEq γ]
    {p q : α→ℝ} {ε : ℝ} (h : EventTVBound p q ε) (f : α→γ) :
    EventTVBound (pushMass f p) (pushMass f q) ε := by
  intro s
  rw [eventMass_pushMass,eventMass_pushMass]
  exact h _

set_option maxHeartbeats 3000000 in
/-- At low density, conditioning the whole reference graph on no triangles
does not materially change any observable of a capped fine history.
The fine transcript may be fully adaptive; the only locality assumption
is that each queried edge touches a discovered vertex. This theorem does
not claim that the entire unqueried ER graph is unchanged by the veto. -/
theorem er_triangle_veto_on_fine_prefix
    (F : AnchoredExposure V (Finset V) State) (hF : ∀ e,F.vertices e=e)
    (R : Finset V) (q : ℝ) (hp : 0≤q) (hq : q≤1)
    (n : ℕ) (s : State) (K : ℕ) (hK : ∀ x,(F.discovered (F.run x n s)).card≤K)
    (g : List (Finset V×Bool)→β) :
    let p := bitField (E:=Finset V) q hp hq
    let A := vetoWeight (erTriangleFree R)
    let τ := fun x => F.readTrace x n s
    let c := (1-q^3)^R.card.choose 3
    let E := (R.card.choose 3:ℝ)*(3*(R.card:ℝ))*(q^5+q^6)
    let d := ((K:ℝ)*(R.card.choose 2:ℝ))*q^3
    E+d<c →
    EventTVBound (pushMass (g∘τ) (tiltedMass p A)) (pushMass (g∘τ) p.mass)
      (d/(c-E)+(E+d)/(c-(E+d))) := by
  dsimp only
  intro h
  let p := bitField (E:=Finset V) q hp hq
  let A := vetoWeight (erTriangleFree R)
  let B := vetoWeight (fun x => erTriangleFree (R\F.discovered (F.run x n s)) x)
  let τ := fun x => F.readTrace x n s
  let c := (1-q^3)^R.card.choose 3
  let E := (R.card.choose 3:ℝ)*(3*(R.card:ℝ))*(q^5+q^6)
  let d := ((K:ℝ)*(R.card.choose 2:ℝ))*q^3
  let w := fun x => eventProb p (erTriangleFree (R\F.discovered (F.run x n s)))
  change E+d<c at h
  change EventTVBound (pushMass (g∘τ) (tiltedMass p A)) (pushMass (g∘τ) p.mass)
    (d/(c-E)+(E+d)/(c-(E+d)))
  have hd : 0≤d := by unfold d; positivity
  have hpLower : c-E≤eventProb p (erTriangleFree R) := by
    have H := (abs_le.mp (er_triangle_free_product_approx R q hp hq)).1
    change -E≤eventProb p (erTriangleFree R)-c at H
    linarith only [H]
  have hDen : 0<c-E := by linarith only [h,hd]
  have hPos := hDen.trans_le hpLower
  have hR := er_veto_remainder_conditioned_tv F hF R q hp hq n s K hK hPos
  have H : q^3*(K:ℝ)*(R.card.choose 2:ℝ)=d := by unfold d; ring
  dsimp only at hR
  rw [H] at hR
  have hR' := reference_push_tv_any_target hR (g∘τ)
  have hR'' : EventTVBound (pushMass (g∘τ) (tiltedMass p A)) (pushMass (g∘τ) (tiltedMass p B))
      (d/(c-E)) := fun T => (hR' T).trans (div_le_div_of_nonneg_left hd hDen hpLower)
  have hFlat : meanAbs p w c≤E+d := by
    unfold meanAbs mean
    calc
      _ ≤ ∑ x,p.mass x*(E+d) := by
        apply sum_le_sum
        intro x _
        have hcard : ((F.discovered (F.run x n s)).card : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK x
        have H := er_triangle_free_residual_near_common R (F.discovered (F.run x n s)) q hp hq
        exact mul_le_mul_of_nonneg_left
          (H.trans (add_le_add (le_refl E) (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcard (Nat.cast_nonneg (R.card.choose 2)))
            (pow_nonneg hp 3)))) (p.nonneg x)
      _ = _ := by rw [←sum_mul,p.total,one_mul]
  have hW := reference_push_tv_any_target (normalized_tilt_total_variation p w c (E+d) hFlat h) (g∘τ)
  have hEq := reference_residual_tilt_projected F hF R q hp hq n s g
  dsimp only at hEq
  rw [←hEq] at hW
  exact eventTVBound_triangle hR'' hW

end
end JSP960.CriticalQuery.Reference
