module

public import TrueFourCycleIndependentOffNativeSharedUnequalActualWordBits
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Actual anchor-sharing implies the forced plan mask for the
canonical raw-word decoder, at arbitrary trunk and arm lengths.
Only the two entrances and the common chronological trunk are free. -/
theorem off_native_shared_unequal_actual_forced_plan
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (hUnique : ∀ t∈C.roster,∀ u∈C.roster,t.c=u.c→t=u)
    (root : Edge) (h0 : C.φ 0=root.1) (h1 : C.φ 1=root.2)
    (e f : Edge) (he : e∈C.graph) (hf : f∈C.graph) (k : ℕ)
    (x : ℕ) (hxe : x∈offExposeEndpoints e) (hxf : x∈offExposeEndpoints f) :
    let V := degreeGateResourceAddress C hs e he
    let W := degreeGateResourceAddress C hs f hf
    ∀ (hk : k≤V.length), k≤W.length →
      (∀ j,DegreeGateSharedIndex V W j↔j<k) →
      degreeGatePhysicalForkCode root V W k hk∈
        offNativeSharedUnequalForcedPlans k (V.length-k) (W.length-k) := by
  intro V W hk hk' hCut
  obtain ⟨s,hs₀,hS,A,hA,hPA⟩ := off_short_actual_atlas_prefix_resource C hs
    (V.take k) (V.drop k) e he (List.take_append_drop k V).symm
  obtain ⟨t,ht₀,hT,B,hB,hPB⟩ := off_short_actual_atlas_prefix_resource C hs
    (W.take k) (W.drop k) f hf (List.take_append_drop k W).symm
  have hLenS : (degreeGateResourceAddress C hs s hs₀).length=k := by simp [hS,Nat.min_eq_left hk]
  have hLenT : (degreeGateResourceAddress C hs t ht₀).length=k := by simp [hT,Nat.min_eq_left hk']
  have hVE : V=degreeGateResourceAddress C hs s hs₀++V.drop k := by
    rw [hS,List.take_append_drop]
  have hWF : W=degreeGateResourceAddress C hs t ht₀++W.drop k := by
    rw [hT,List.take_append_drop]
  obtain ⟨hxS,hxT⟩ := off_native_shared_anchor_actual_prefix_top C hs hUnique e f s t he hf hs₀ ht₀
    (V.drop k) (W.drop k) k x hVE hWF hLenS hLenT hCut hxe hxf
  obtain ⟨hxs,hxA⟩ := off_short_actual_atlas_anchor_persistence C s e A hA x hxS hxe
  obtain ⟨hxt,hxB⟩ := off_short_actual_atlas_anchor_persistence C t f B hB x hxT hxf
  have hLeft := off_native_actual_word_forced_after_prefix C hs s e hs₀ he A hA x hxs hxA root h0 h1
  have hRight := off_native_actual_word_forced_after_prefix C hs t f ht₀ hf B hB x hxt hxB root h0 h1
  rw [hLenS] at hLeft
  rw [hLenT] at hRight
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro j hj hj₀ hj₁
  let M := degreeGatePhysicalForkMergedLabels root V W k
  have hM : j.val<M.length := by
    rw [degree_gate_fork_merge_labels_length root V W k hk]
    exact j.isLt
  let z := M[j.val]'hM
  have hRead : M[j.val]?=some z := List.getElem?_eq_getElem hM
  change z.2=true
  have hMerge : M=degreeGateOrientedWords root V++(degreeGateOrientedWords root W).drop k := rfl
  rw [hMerge] at hRead
  by_cases hlt : j.val<V.length
  · rw [List.getElem?_append_left (by simpa using hlt)] at hRead
    exact hLeft j.val (by omega) z hRead
  · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt hlt),
      List.getElem?_drop,degree_gate_oriented_words_length] at hRead
    have hTot : k+(V.length-k)=V.length := Nat.add_sub_of_le hk
    have hAfter : k<k+(j.val-V.length) := by
      have hh : j.val≠V.length := fun h=>hj₁ (h.trans hTot.symm)
      omega
    exact hRight (k+(j.val-V.length)) hAfter z hRead

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
