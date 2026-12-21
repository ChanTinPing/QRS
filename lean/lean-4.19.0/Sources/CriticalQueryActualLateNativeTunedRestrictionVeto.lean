module

public import CriticalQueryActualLateNativeNestedCondition
public import CriticalQueryReferenceTriangleDiscoveries
@[expose] public section

/-! Under a common independent-edge law, the cost of replacing the
small-roster triangle veto with the large-roster veto is bounded by
triangles touching discarded vertices, not by all hidden edge bits. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem native_reference_nested_veto_tv (S R : Finset V) (hs : S⊆R)
    (q : ℝ) (hq : 0<q) (h1 : q<1) :
    let P := bitField (E:=Finset V) q hq.le h1.le
    halfMassL1 (criticalReferenceTFLaw S q hq h1) (criticalReferenceTFLaw R q hq h1) ≤
      (((R\S).card:ℝ)*(R.card.choose 2:ℝ)*q^3)/eventProb P (erTriangleFree S) := by
  intro P
  let A := erTriangleFree S
  let B := erTriangleFree R
  have hBA (x : Finset V→Bool) (hx : B x) : A x := by
    intro t ht
    obtain ⟨ht₁,ht₂⟩ := mem_powersetCard.mp ht
    exact hx t (mem_powersetCard.mpr ⟨ht₁.trans hs,ht₂⟩)
  have hA : 0<eventProb P A := eventProb_of_positive_atom _ _ (fun _=>false)
    (reference_zero_bits_triangle_free S) (er_bit_atom_positive hq h1 _)
  have hB : 0<eventProb P B := eventProb_of_positive_atom _ _ (fun _=>false)
    (reference_zero_bits_triangle_free R) (er_bit_atom_positive hq h1 _)
  have hAB : (fun x=>A x∧B x)=B := funext fun x=>propext ⟨And.right,fun h=>⟨hBA x h,h⟩⟩
  let U := nativeConditionalFiniteLaw P A hA
  have hB' : 0<eventProb U B := by
    rw [native_conditioned_eventProb_ratio,hAB]
    exact div_pos hB hA
  have hAB' : 0<eventProb P (fun x=>A x∧B x) := by rwa [hAB]
  have hEq : nativeConditionalFiniteLaw U B hB'=nativeConditionalFiniteLaw P B hB := by
    rw [native_nested_finite_conditioning P A B hA hB' hAB']
    apply eqLaw_of_mass
    funext x
    rw [native_conditional_mass_at,native_conditional_mass_at]
    by_cases hx : B x
    · simp [hx,hBA x hx,hAB]
    · simp [hx,hAB]
  have hUS : U=criticalReferenceTFLaw S q hq h1 := rfl
  have hUR : nativeConditionalFiniteLaw P B hB=criticalReferenceTFLaw R q hq h1 := rfl
  rw [←hUS,←hUR,←hEq,native_conditioning_half_l1_exact,native_conditioned_eventProb_ratio]
  apply div_le_div_of_nonneg_right _ hA.le
  let D := (triangleRoster R).filter (fun t=>¬Disjoint t (R\S))
  refine (eventProb_mono P _ (fun x=>∃ t∈D,allPresent (triangleMask t) x) ?_).trans ?_
  · intro x hx
    obtain ⟨hS,hR⟩:=hx
    change ¬ (∀ i∈triangleRoster R,¬allPresent (triangleMask i) x) at hR
    push_neg at hR
    obtain ⟨t,ht,hT⟩ := hR
    refine ⟨t,mem_filter.mpr ⟨ht,?_⟩,hT⟩
    intro hd
    have htS : t⊆S := by
      intro v hv
      have hvR := (mem_powersetCard.mp ht).1 hv
      by_cases hnv : v∈S
      · exact hnv
      · exact False.elim ((Finset.disjoint_left.mp hd hv) (mem_sdiff.mpr ⟨hvR,hnv⟩))
    exact hS t (mem_powersetCard.mpr ⟨htS,(mem_powersetCard.mp ht).2⟩) hT
  · have hU := eventProb_union_le P D (fun t=>allPresent (triangleMask t))
    have hProb (t : Finset V) (ht : t∈D) : eventProb P (allPresent (triangleMask t))=q^3 := by
      rw [eventProb_all_present,triangleMask_card (mem_filter.mp ht).1]
    rw [sum_congr rfl hProb,sum_const,nsmul_eq_mul] at hU
    have hd : (D.card:ℝ)≤((R\S).card:ℝ)*(R.card.choose 2:ℝ) := by
      exact_mod_cast touched_triangle_templates_card R (R\S)
    exact hU.trans (mul_le_mul_of_nonneg_right hd (by positivity))

#print axioms native_reference_nested_veto_tv
end
end JSP960.CriticalQuery.FixedSample

