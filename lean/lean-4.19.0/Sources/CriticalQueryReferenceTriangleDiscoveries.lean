module

public import CriticalQueryReferenceFirstHitTriangle
public import CriticalQueryReferenceERTriangleVeto
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset
open scoped BigOperators
noncomputable section
variable {V State : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem triangleRoster_through_card (R : Finset V) (v : V) :
    ((triangleRoster R).filter (fun t => v∈t)).card≤R.card.choose 2 := by
  have hsub : (triangleRoster R).filter (fun t => v∈t) ⊆
      (R.powersetCard 2).image (fun t => insert v t) := by
    intro t ht
    obtain ⟨ht,hv⟩ := mem_filter.mp ht
    obtain ⟨hR,hC⟩ := mem_powersetCard.mp ht
    apply mem_image.mpr
    refine ⟨t.erase v,mem_powersetCard.mpr ⟨(erase_subset _ _).trans hR,?_⟩,insert_erase hv⟩
    rw [card_erase_of_mem hv,hC]
  exact (card_le_card hsub).trans (card_image_le.trans_eq (card_powersetCard _ _))

omit [Fintype V] in
theorem touched_triangle_templates_card (R D : Finset V) :
    ((triangleRoster R).filter (fun t => ¬Disjoint t D)).card≤D.card*R.card.choose 2 := by
  classical
  let A (v : V) := (triangleRoster R).filter (fun t => v∈t)
  have H : (triangleRoster R).filter (fun t => ¬Disjoint t D) ⊆ D.biUnion A := by
    intro t ht
    obtain ⟨ht,h⟩ := mem_filter.mp ht
    obtain ⟨v,hv⟩ := not_disjoint_iff_nonempty_inter.mp h
    exact mem_biUnion.mpr ⟨v,(mem_inter.mp hv).2,mem_filter.mpr ⟨ht,(mem_inter.mp hv).1⟩⟩
  calc
    _ ≤ (D.biUnion A).card := card_le_card H
    _ ≤ ∑ v∈D,(A v).card := card_biUnion_le
    _ ≤ ∑ _v∈D,R.card.choose 2 := sum_le_sum (fun v _ => triangleRoster_through_card R v)
    _ = _ := by simp

omit [Fintype V] in
theorem eventProb_hits_total_le {α : Type*} [Fintype α] (p : FiniteLaw α)
    (R : Finset V) (D : α→Finset V) (K : ℕ) (hK : ∀ x,(D x).card≤K) :
    ∑ t∈triangleRoster R,eventProb p (fun x => ¬Disjoint t (D x))≤(K:ℝ)*(R.card.choose 2:ℝ) := by
  classical
  unfold eventProb
  rw [sum_comm]
  calc
    _ ≤ ∑ x : α,p.mass x*((K:ℝ)*(R.card.choose 2:ℝ)) := by
      apply sum_le_sum
      intro x _
      have H := touched_triangle_templates_card R (D x)
      have H' := H.trans (Nat.mul_le_mul_right _ (hK x))
      have hSum :
        (∑ t∈triangleRoster R,@ite ℝ (¬Disjoint t (D x)) (Classical.propDecidable _) (p.mass x) 0)=
          ∑ t∈(triangleRoster R).filter (fun t => ¬Disjoint t (D x)),p.mass x := by
        rw [sum_filter]
        apply sum_congr rfl
        intro t ht
        by_cases h : Disjoint t (D x) <;> simp [h]
      rw [hSum,sum_const,nsmul_eq_mul]
      have HL : (((triangleRoster R).filter (fun t => ¬Disjoint t (D x))).card:ℝ)
           ≤(K:ℝ)*(R.card.choose 2:ℝ) := by exact_mod_cast H'
      rw [mul_comm (p.mass x)]
      exact mul_le_mul_of_nonneg_right HL (p.nonneg x)
    _ = _ := by rw [←sum_mul,p.total,one_mul]

set_option maxHeartbeats 2300000 in
theorem er_discovered_triangle_veto_loss
    (F : AnchoredExposure V (Finset V) State) (hF : ∀ e,F.vertices e=e)
    (R : Finset V) (q : ℝ) (hp : 0≤q) (hq : q≤1) (n : ℕ) (s : State)
    (K : ℕ) (hK : ∀ x,(F.discovered (F.run x n s)).card≤K) :
    let p := bitField (E:=Finset V) q hp hq
    eventProb p (fun x => ∃ t∈triangleRoster R,allPresent (triangleMask t) x∧F.hits t n s x)≤
      q^3*(K:ℝ)*(R.card.choose 2:ℝ) := by
  let p := bitField (E:=Finset V) q hp hq
  dsimp only
  have H := eventProb_union_le p (triangleRoster R)
    (fun t x => allPresent (triangleMask t) x∧F.hits t n s x)
  refine H.trans ?_
  have HE : (∑ t∈triangleRoster R,
      eventProb p (fun x => allPresent (triangleMask t) x∧F.hits t n s x)) =
      ∑ t∈triangleRoster R,q^3*eventProb p (F.hits t n s) := by
    apply sum_congr rfl
    intro t ht
    exact er_triangle_hit_factor F hF q hp hq R t ht n s
  rw [HE,←Finset.mul_sum]
  have hD := eventProb_hits_total_le p R (fun x => F.discovered (F.run x n s)) K hK
  exact (mul_le_mul_of_nonneg_left hD (pow_nonneg hp _)).trans_eq (by ring)

end
end JSP960.CriticalQuery.Reference
