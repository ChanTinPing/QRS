module

public import TrueFourCycleIndependentOffFreshAncestryPrefixSplit
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- In the same synthetic atlas the raw shared cut is exactly the
length test on an ancestor's actual resource address. Membership of
the shared prefix is not inferred from physical edge equality. -/
theorem off_fresh_actual_ancestry_intersection_eq
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (e f : Edge) (he : e∈S.graph) (hf : f∈S.graph) (k : ℕ)
    (hCut : ∀ i, DegreeGateSharedIndex (degreeGateResourceAddress S hs e he)
      (degreeGateResourceAddress S hs f hf) i ↔ i<k) :
    let L := (degreeGateAncestralBirths S hs e he).toFinset
    let R := (degreeGateAncestralBirths S hs f hf).toFinset
    L ∩ R = L.filter (fun o => (degreeGateCandidateCode S hs o).1.length < k) := by
  intro L R
  let code := degreeGateCandidateCode S hs
  let V := degreeGateResourceAddress S hs e he
  let W := degreeGateResourceAddress S hs f hf
  have hL : L ⊆ S.roster := (degree_gate_ancestral_births_geom S hs e he).1
  have hR : R ⊆ S.roster := (degree_gate_ancestral_births_geom S hs f hf).1
  have hRawL (o : Offer) (ho : o∈L) : ∃ i : Fin V.length,degreeGateAncestorAt V i=code o :=
    (degree_gate_ancestor_at_all V (code o)).mp
      ((degree_gate_ancestral_code_atlas S hs e he (code o)).mp (Finset.mem_image_of_mem _ ho))
  have hRawR (o : Offer) (ho : o∈R) : ∃ i : Fin W.length,degreeGateAncestorAt W i=code o :=
    (degree_gate_ancestor_at_all W (code o)).mp
      ((degree_gate_ancestral_code_atlas S hs f hf (code o)).mp (Finset.mem_image_of_mem _ ho))
  ext o
  simp only [Finset.mem_inter,Finset.mem_filter]
  change (o∈L ∧ o∈R) ↔ (o∈L ∧ (code o).1.length<k)
  constructor
  · rintro ⟨hl,hr⟩
    obtain ⟨i,hi⟩ := hRawL o hl
    obtain ⟨j,hj⟩ := hRawR o hr
    have hEq := hi.trans hj.symm
    have hij := (degree_gate_common_ancestor_indices V W i j hEq).1
    have hj' : i.1<W.length := hij.symm ▸ j.2
    have heJ : (⟨i.1,hj'⟩ : Fin W.length)=j := Fin.ext hij
    have hShare : DegreeGateSharedIndex V W i.1 := by
      refine ⟨i.2,hj',?_⟩
      change degreeGateAncestorAt V i = degreeGateAncestorAt W ⟨i.1,hj'⟩
      rw [heJ]
      exact hEq
    have hLen : (code o).1.length=i.1 := by
      rw [←hi,degree_gate_ancestor_at_length]
    exact ⟨hl,hLen.symm ▸ (hCut i.1).mp hShare⟩
  · rintro ⟨hl,hlen⟩
    obtain ⟨i,hi⟩ := hRawL o hl
    have hLen : (code o).1.length=i.1 := by
      rw [←hi,degree_gate_ancestor_at_length]
    obtain ⟨_,hw,hEq⟩ := (hCut i.1).mpr (hLen ▸ hlen)
    have hw' : DegreeGateStrictCone (code o) W :=
      (degree_gate_ancestor_at_all W (code o)).mpr ⟨⟨i.1,hw⟩,hEq.symm.trans hi⟩
    obtain ⟨p,hp,hSame⟩ := Finset.mem_image.mp
      ((degree_gate_ancestral_code_atlas S hs f hf (code o)).mpr hw')
    have hpEq : p=o := by
      apply degree_gate_offer_address_injective S hs p o (hR hp) (hL hl)
      simpa only [code,degreeGateCandidateCode,dite_eq_left (hR hp),dite_eq_left (hL hl)] using hSame
    exact ⟨hl,hpEq ▸ hp⟩

#print axioms off_fresh_actual_ancestry_intersection_eq
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
