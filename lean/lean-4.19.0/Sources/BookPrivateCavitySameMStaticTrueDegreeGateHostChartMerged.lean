module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostChartAncestorAt
public import BookPrivateCavitySameMStaticTrueDegreeGateAncestralPrefix
public import BookPrivateCavitySameMStaticTrueDegreeGateHostForkSupport
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_chart_merged_disjoint (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (e f : Edge) (he : e∈C.graph) (hf : f∈C.graph) (k : ℕ)
    (hk : ∀ i,DegreeGateSharedIndex (degreeGateResourceAddress C hs e he)
      (degreeGateResourceAddress C hs f hf) i → i<k) :
    ∀ t∈degreeGateAncestralBirths C hs e he,
      t∉(degreeGateAncestralBirths C hs f hf).drop k := by
  let X := degreeGateAncestralBirths C hs e he
  let Y := degreeGateAncestralBirths C hs f hf
  intro t ht0 ht1
  obtain ⟨i,hi⟩ := List.getElem?_of_mem ht0
  obtain ⟨j,hj⟩ := List.getElem?_of_mem ht1
  change X[i]?=some t at hi
  change (Y.drop k)[j]?=some t at hj
  rw [List.getElem?_drop] at hj
  obtain ⟨hiX,heX⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hjY,heY⟩ := List.getElem?_eq_some_iff.mp hj
  have hX := degree_gate_chart_ancestor_index C hs e he ⟨i,hiX⟩
  have hY := degree_gate_chart_ancestor_index C hs f hf ⟨k+j,hjY⟩
  change degreeGateCandidateCode C hs X[i] = _ at hX
  change degreeGateCandidateCode C hs Y[k+j] = _ at hY
  rw [heX] at hX
  rw [heY] at hY
  have hSame := hX.symm.trans hY
  have hEq : i=k+j := (degree_gate_common_ancestor_indices _ _ _ _ hSame).1
  have hi' : i<(degreeGateResourceAddress C hs e he).length := by
    rwa [degree_gate_chart_word_length C hs (C.roster.image C.physical) (fun t h=>mem_image_of_mem _ h)]
  have hj' : k+j<(degreeGateResourceAddress C hs f hf).length := by
    rwa [degree_gate_chart_word_length C hs (C.roster.image C.physical) (fun t h=>mem_image_of_mem _ h)]
  have hiF : i<(degreeGateResourceAddress C hs f hf).length := hEq.symm ▸ hj'
  have EQ : (⟨k+j,hj'⟩ : Fin (degreeGateResourceAddress C hs f hf).length)=⟨i,hiF⟩ :=
    Fin.ext hEq.symm
  have hBad := hk i ⟨hi',hiF,hSame.trans (congrArg (degreeGateAncestorAt _) EQ)⟩
  omega

theorem degree_gate_chart_merged_ancestry_nodup (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (e f : Edge) (he : e∈C.graph) (hf : f∈C.graph) (k : ℕ)
    (hk : ∀ i,DegreeGateSharedIndex (degreeGateResourceAddress C hs e he)
      (degreeGateResourceAddress C hs f hf) i → i<k) :
    (degreeGateAncestralBirths C hs e he++(degreeGateAncestralBirths C hs f hf).drop k).Nodup := by
  have hN (x : Edge) (hx : x∈C.graph) : (degreeGateAncestralBirths C hs x hx).Nodup :=
    ((degree_gate_ancestral_top_order C hs x hx).2.imp (fun h => fun hEq => by rw [hEq] at h; exact Nat.lt_irrefl _ h))
  apply List.nodup_append.mpr
  refine ⟨hN e he,(hN f hf).drop,?_⟩
  intro t ht b hb heq
  subst b
  exact degree_gate_chart_merged_disjoint C hs e f he hf k hk t ht hb

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
