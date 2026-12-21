module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostRepeatedDecode
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- Decode with any covering chronological reindex schedule. -/
theorem degree_gate_arbitrary_fork_decode (T : Finset Offer) (e : ℕ×ℕ) (p : Option Offer)
    (V W V' W' : DegreeGateWord) (k : ℕ)
    (hV : degreeGateAllowedWord T (degreeGateOrderedState e) p V)
    (hW : degreeGateAllowedWord T (degreeGateOrderedState e) p W)
    (hV' : degreeGateAllowedWord T (degreeGateOrderedState e) p V')
    (hW' : degreeGateAllowedWord T (degreeGateOrderedState e) p W')
    (hLL : V.length=V'.length) (hLR : W.length=W'.length)
    (hk : k≤V.length) (hk' : k≤V'.length)
    (hShared : ∀ i<k,DegreeGateSharedIndex V W i)
    (hShared' : ∀ i<k,DegreeGateSharedIndex V' W' i) :
    let F := degreeGatePhysicalForkMergedTrace e V W k
    let F' := degreeGatePhysicalForkMergedTrace e V' W' k
    let D := degreeGatePhysicalForkCode e V W k hk
    let D' := degreeGatePhysicalForkCode e V' W' k hk'
    ∀ (Z : List ℕ), (∀ i < F.length,i∈Z) →
      (∀ (i : Fin (k+(V.length-k)+(W.length-k))) (j : Fin (k+(V'.length-k)+(W'.length-k))),
        i.val = j.val → D.1 i = D'.1 j) → D.2=D'.2 →
      (degreeGateReindexTrace F Z).map Prod.snd = (degreeGateReindexTrace F' Z).map Prod.snd →
      V=V' ∧ W=W' := by
  intro F F' D D' Z hCover hCode hBit hZ
  have hLen : F.length=F'.length := by
    simp [F,F',degreeGatePhysicalForkMergedTrace,degreeGateRealWordTrace,
      degree_gate_oriented_trace_length,hLL,hLR]
  have hLabels : F.map Prod.snd=F'.map Prod.snd := by
    apply degree_gate_reindex_map_injective F F' Z Prod.snd ((0,0),0) hLen hCover
    simpa only [degreeGateReindexTrace,List.map_map,Function.comp_def] using hZ
  rw [degree_gate_fork_trace_map_labels,degree_gate_fork_trace_map_labels] at hLabels
  apply degree_gate_fork_word_pair_injective T e p V W V' W' k hV hW hV' hW'
    hLL hShared hShared' hBit
  let A := degreeGatePhysicalForkMergedLabels e V W k
  let B := degreeGatePhysicalForkMergedLabels e V' W' k
  have hA := degree_gate_fork_merge_labels_length e V W k hk
  have hB := degree_gate_fork_merge_labels_length e V' W' k hk'
  have hN : A.length=B.length := by rw [hA,hB,hLL,hLR]
  apply List.ext_getElem hN
  intro i hi hj
  have hF : A[i].1=B[i].1 := by
    have H := congrArg (fun C : List ℕ => C[i]?) hLabels
    change (A.map Prod.fst)[i]?=(B.map Prod.fst)[i]? at H
    simpa [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using H
  have hS : A[i].2=B[i].2 :=
    hCode ⟨i,hA ▸ hi⟩ ⟨i,hB ▸ hj⟩ rfl
  exact Prod.ext hF hS

#print axioms degree_gate_arbitrary_fork_decode

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
