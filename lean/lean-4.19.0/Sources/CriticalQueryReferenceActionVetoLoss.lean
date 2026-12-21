module

public import CriticalQueryReferenceActionFirstHit
public import CriticalQueryReferenceVetoWeight
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem eventProb_hits_total_le_mean {α : Type*} [Fintype α] (p : FiniteLaw α)
    (R : Finset V) (D : α→Finset V) :
    ∑ t∈triangleRoster R,eventProb p (fun x => ¬Disjoint t (D x))≤
      mean p (fun x => ((D x).card:ℝ))*(R.card.choose 2:ℝ) := by
  classical
  unfold eventProb
  rw [sum_comm]
  calc
    _ ≤ ∑ x : α,p.mass x*(((D x).card:ℝ)*(R.card.choose 2:ℝ)) := by
      apply sum_le_sum
      intro x _
      have H := touched_triangle_templates_card R (D x)
      have hSum :
        (∑ t∈triangleRoster R,@ite ℝ (¬Disjoint t (D x)) (Classical.propDecidable _) (p.mass x) 0)=
          ∑ t∈(triangleRoster R).filter (fun t => ¬Disjoint t (D x)),p.mass x := by
        rw [sum_filter]
        apply sum_congr rfl
        intro t ht
        by_cases h : Disjoint t (D x) <;> simp [h]
      rw [hSum,sum_const,nsmul_eq_mul]
      have HL : (((triangleRoster R).filter (fun t => ¬Disjoint t (D x))).card:ℝ)
           ≤((D x).card:ℝ)*(R.card.choose 2:ℝ) := by exact_mod_cast H
      rw [mul_comm (p.mass x)]
      exact mul_le_mul_of_nonneg_right HL (p.nonneg x)
    _ = _ := by unfold mean; rw [sum_mul]; simp only [mul_assoc]

/-- The late reference veto needs only a mean discovered size; no
artificial hard-cap hypothesis on the overshooting action is required. -/
theorem referenceAction_veto_loss (R : Finset V) (g : RefFIFOState V→Prop)
    (q : ℝ) (hp : 0≤q) (hq : q≤1) (i : ℕ) :
    let p := bitField (E:=Finset V) q hp hq
    let D := fun x => (referenceActionState R g x i).found
    eventProb p (fun x => ∃ t∈triangleRoster R,allPresent (triangleMask t) x∧¬Disjoint t (D x))≤
      q^3*mean p (fun x => ((D x).card:ℝ))*(R.card.choose 2:ℝ) := by
  classical
  dsimp only
  let p := bitField (E:=Finset V) q hp hq
  let D := fun x => (referenceActionState R g x i).found
  have H := eventProb_union_le p (triangleRoster R)
    (fun t x => allPresent (triangleMask t) x∧¬Disjoint t (D x))
  refine H.trans ?_
  have HE : (∑ t∈triangleRoster R,
      eventProb p (fun x => allPresent (triangleMask t) x∧¬Disjoint t (D x))) =
      ∑ t∈triangleRoster R,q^3*eventProb p (fun x => ¬Disjoint t (D x)) := by
    apply sum_congr rfl
    intro t ht
    exact referenceAction_triangle_hit_factor R t g ht q hp hq i
  rw [HE,←mul_sum]
  have hD := eventProb_hits_total_le_mean p R D
  exact (mul_le_mul_of_nonneg_left hD (pow_nonneg hp _)).trans_eq (by ring)

end
end JSP960.CriticalQuery.Reference
