module

public import CriticalQueryReferenceActionVetoLoss
public import CriticalQueryReferenceActionTilt
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V β : Type*} [Fintype V] [DecidableEq V] [DecidableEq β]

set_option maxHeartbeats 2500000 in
/-- The actual reference augmented stopping tape may be passed through
any observable. Its whole-graph triangle veto costs only the expected
visited-size term and the usual ER triangle-dependency approximation. -/
theorem referenceAction_veto_augmented_tv
    (R : Finset V) (g : RefFIFOState V→Prop)
    (q : ℝ) (hp : 0<q) (hq : q<1) (i : ℕ)
    (f : ((ℕ×List (Finset V×Bool))×(Finset V→Option Bool))→β) :
    let p := bitField (E:=Finset V) q hp.le hq.le
    let τ := referenceActionAugmentedTape R g i
    let D := fun x => (referenceActionState R g x i).found
    let c := (1-q^3)^R.card.choose 3
    let E := (R.card.choose 3:ℝ)*(3*(R.card:ℝ))*(q^5+q^6)
    let d := q^3*mean p (fun x=>((D x).card:ℝ))*(R.card.choose 2:ℝ)
    E+d<c →
    EventTVBound (pushMass (f∘τ) (tiltedMass p (vetoWeight (erTriangleFree R))))
      (pushMass (f∘τ) p.mass) (d/(c-E)+(E+d)/(c-(E+d))) := by
  classical
  dsimp only
  let p := bitField (E:=Finset V) q hp.le hq.le
  let τ := referenceActionAugmentedTape R g i
  let D := fun x => (referenceActionState R g x i).found
  let A := vetoWeight (erTriangleFree R)
  let B := vetoWeight (fun x => erTriangleFree (R\D x) x)
  let w := fun x => eventProb p (erTriangleFree (R\D x))
  let c := (1-q^3)^R.card.choose 3
  let E := (R.card.choose 3:ℝ)*(3*(R.card:ℝ))*(q^5+q^6)
  let d := q^3*mean p (fun x=>((D x).card:ℝ))*(R.card.choose 2:ℝ)
  change E+d<c → EventTVBound (pushMass (f∘τ) (tiltedMass p A))
    (pushMass (f∘τ) p.mass) (d/(c-E)+(E+d)/(c-(E+d)))
  intro h
  have hd : 0≤d := mul_nonneg (mul_nonneg (pow_nonneg hp.le _)
    (sum_nonneg (fun x _=>mul_nonneg (p.nonneg x) (Nat.cast_nonneg _)))) (Nat.cast_nonneg _)
  have hpLower : c-E≤eventProb p (erTriangleFree R) := by
    have H := (abs_le.mp (er_triangle_free_product_approx R q hp.le hq.le)).1
    change -E≤eventProb p (erTriangleFree R)-c at H
    linarith only [H]
  have hDen : 0<c-E := by linarith only [h,hd]
  have hA : mean p A=eventProb p (erTriangleFree R) := mean_vetoWeight p _
  have hAm : 0<mean p A := hA.symm ▸ hDen.trans_le hpLower
  have hB : ∀ x,0≤B x := by intro x; unfold B vetoWeight; split <;> norm_num
  have hMono : ∀ x,A x≤B x := by
    intro x
    unfold A B vetoWeight
    by_cases h : erTriangleFree R x
    · simp [h,erTriangleFree_mono sdiff_subset x h]
    · simp [h]; split <;> norm_num
  have hBm : 0<mean p B := hAm.trans_le
    (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hMono x) (p.nonneg x))
  let bad := fun x => ∃ t∈triangleRoster R,allPresent (triangleMask t) x∧¬Disjoint t (D x)
  have e : mean p (fun x => |A x-B x|)≤eventProb p bad := by
    unfold mean eventProb
    apply sum_le_sum
    intro x _
    by_cases hA₀ : erTriangleFree R x
    · have hB₀ := erTriangleFree_mono (S:=R\D x) sdiff_subset x hA₀
      simp [A,B,vetoWeight,hA₀,hB₀]; split <;> simp [p.nonneg]
    · by_cases hB₀ : erTriangleFree (R\D x) x
      · have hBad : bad x := missing_veto_triangle _ _ _ hA₀ hB₀
        simp [A,B,vetoWeight,hA₀,hB₀,hBad]
      · simp [A,B,vetoWeight,hA₀,hB₀]; split <;> simp [p.nonneg]
  have e' : mean p (fun x=>|A x-B x|)≤d :=
    e.trans (referenceAction_veto_loss R g q hp.le hq.le i)
  have hR := reference_push_tv_any_target (nearby_conditioning_tv p A B d hAm hBm hB e') (f∘τ)
  rw [hA] at hR
  have hR' : EventTVBound (pushMass (f∘τ) (tiltedMass p A)) (pushMass (f∘τ) (tiltedMass p B))
      (d/(c-E)) := fun T => (hR T).trans (div_le_div_of_nonneg_left hd hDen hpLower)
  have hFlat : meanAbs p w c≤E+d := by
    unfold meanAbs mean
    calc
      _ ≤ ∑ x,p.mass x*(E+(q^3*((D x).card:ℝ))*(R.card.choose 2:ℝ)) := by
        apply sum_le_sum
        intro x _
        have H := er_triangle_free_residual_near_common R (D x) q hp.le hq.le
        exact mul_le_mul_of_nonneg_left (H.trans_eq (by
          congr 1
          ring)) (p.nonneg x)
      _ = E+d := by
        simp only [mul_add,sum_add_distrib]
        rw [←sum_mul,p.total,one_mul]
        unfold d mean
        congr 1
        rw [mul_comm (q^3),sum_mul,sum_mul]
        exact sum_congr rfl (fun i _ => by ring)
  have hW := reference_push_tv_any_target (normalized_tilt_total_variation p w c (E+d) hFlat h) (f∘τ)
  have hEq := reference_action_residual_tilt_projected R g q hp hq i f
  dsimp only at hEq
  rw [←hEq] at hW
  exact eventTVBound_triangle hR' hW

end
end JSP960.CriticalQuery.Reference
