module

public import CriticalQueryReferenceFIFORowReadout
public import CriticalQueryTrueResidualForestBernoulliSliceMixture
@[expose] public section

/-! Exact disjoint-set independence and binomial edge-degree readout.
This is the finite product input for the filtered reference mean. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Reference
open scoped Classical
noncomputable section

theorem native_bitfield_embedding_marginal
    {A X : Type*} [Fintype A] [Fintype X] [DecidableEq A] [DecidableEq X]
    (f : A↪X) (q : ℝ) (hq : 0≤q) (h1 : q≤1) (T : (A→Bool)→Prop) :
    eventProb (bitField (E:=X) q hq h1) (fun w=>T (w ∘ f))=
      eventProb (bitField (E:=A) q hq h1) T := by
  let I := (univ : Finset A).map f
  let j : A→↥I := fun a=>⟨f a,mem_map.mpr ⟨a,mem_univ _,rfl⟩⟩
  have hJ : Function.Bijective j := by
    refine ⟨fun a b h=>f.injective (congrArg Subtype.val h),?_⟩
    intro u
    obtain ⟨a,_,ha⟩ := mem_map.mp u.property
    exact ⟨a,Subtype.ext ha⟩
  let e : A≃↥I := Equiv.ofBijective j hJ
  have hR := eventProb_bit_restrict I q hq h1 (fun z=>T (z ∘ e))
  exact hR.trans (reference_bitfield_reindex e q hq h1 T)

theorem native_bitfield_disjoint_masks_independent
    {X : Type*} [Fintype X] [DecidableEq X] (S T : Finset X) (hST : Disjoint S T)
    (q : ℝ) (hq : 0≤q) (h1 : q≤1) (A : (↥S→Bool)→Prop) (B : (↥T→Bool)→Prop) :
    eventProb (bitField (E:=X) q hq h1) (fun w=>A (fun s=>w s.val) ∧ B (fun t=>w t.val))=
      eventProb (bitField (E:=↥S) q hq h1) A*eventProb (bitField (E:=↥T) q hq h1) B := by
  let i : ↥T↪{x : X // x∉S} :=
    ⟨fun t=>⟨t.val,fun h=>Finset.disjoint_left.mp hST h t.property⟩,
     fun a b h=>Subtype.ext (congrArg (fun z : {x : X // x∉S}=>z.val) h)⟩
  have h := eventProb_bit_split S q hq h1 A (fun v=>B (v ∘ i))
  dsimp only at h
  rw [native_bitfield_embedding_marginal i q hq h1 B] at h
  exact h

theorem native_bitfield_count_binomial_tail
    {X : Type*} [Fintype X] [DecidableEq X] (q : ℝ) (hq : 0≤q) (h1 : q≤1) (d : ℕ) :
    eventProb (bitField (E:=X) q hq h1) (fun w=>d≤(forestPositiveSites w).card)=
      ∑ j∈(range (Fintype.card X+1)).filter (fun j=>d≤j),forestBinomialMass (Fintype.card X) q j := by
  let f := fun S : Finset X=>if d≤S.card then (1:ℝ) else 0
  have h := forest_bitfield_mean_card_mixture q hq h1 f
  have hμ : eventProb (bitField (E:=X) q hq h1) (fun w=>d≤(forestPositiveSites w).card)=
      pathMean (bitField (E:=X) q hq h1) (fun w=>f (forestPositiveSites w)) := by
    unfold eventProb pathMean f
    apply sum_congr rfl
    intro w _
    by_cases hh : d≤(forestPositiveSites w).card <;> simp [hh]
  rw [hμ,h,sum_filter]
  apply sum_congr rfl
  intro j hj
  have hJ : j≤(univ : Finset X).card := by simpa using Nat.lt_succ_iff.mp (mem_range.mp hj)
  have he : sliceMean (univ : Finset X) j f=sliceMean (univ : Finset X) j (fun _=>if d≤j then 1 else 0) := by
    unfold sliceMean
    congr 1
    apply sum_congr rfl
    intro U hU
    unfold f
    rw [(mem_powersetCard.mp hU).2]
  rw [he,sliceMean_const _ _ hJ]
  by_cases hj : d≤j <;> simp [hj]

#print axioms native_bitfield_disjoint_masks_independent
#print axioms native_bitfield_count_binomial_tail
end
end JSP960.CriticalQuery.FixedSample

