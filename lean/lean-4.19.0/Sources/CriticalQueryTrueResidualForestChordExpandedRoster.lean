module

public import CriticalQueryTrueResidualForestChordExpandedIntegral
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {V X : Type*} [DecidableEq V]

theorem forest_expanded_words_roster (A C : ForestMarkedChart V X) (H : Finset X)
    (T J : Finset V) (w : V→List V) (hTrace : A.Traces C H T w)
    (B : List V) (hB : B.Nodup) (hBset : B.toFinset=T) :
    let E := B.flatMap (forestCutExpandedWord C J w)
    E.Nodup ∧ E.toFinset=forestExpandedCutSet C T J w := by
  dsimp only
  have hWords (i : V) (hi : i∈B) :
      (forestCutExpandedWord C J w i).Nodup ∧
      ∀ v∈forestCutExpandedWord C J w i,v∈w i := by
    have ht : i∈T := hBset ▸ List.mem_toFinset.mpr hi
    have hT := hTrace.1 i ht
    by_cases h : i∈J ∨ C.parent i=none
    · have hiw := forest_chart_chain_terminal_mem A _ (w i) i hT.2.1 hT.2.2.1
      simp [forestCutExpandedWord,forestCutExpansionSlots,h,hiw]
    · obtain ⟨he,_,_⟩ := forest_chart_trace_drop_last A C H T w hTrace i ht
      have he' : forestCutExpandedWord C J w i=w i := by
        simpa [forestCutExpandedWord,forestCutExpansionSlots,h] using he
      simpa [he'] using hT.1
  refine ⟨List.nodup_flatMap.mpr ⟨fun i hi=>(hWords i hi).1,?_⟩,?_⟩
  · exact (List.Pairwise.and_mem.mp hB).imp (fun {i j} h v hvi hvj=>
      hTrace.2 i (hBset ▸ List.mem_toFinset.mpr h.1) j (hBset ▸ List.mem_toFinset.mpr h.2.1) h.2.2
        ((hWords i h.1).2 v hvi) ((hWords j h.2.1).2 v hvj))
  · rw [List.toFinset_eq_of_perm _ _ (forest_expansion_roster_perm_core C J w B)]
    ext v
    simp only [List.mem_toFinset,List.mem_append,List.mem_flatMap,forestExpandedCutSet,
      mem_union,mem_biUnion]
    simp only [←hBset,List.mem_toFinset,or_comm]
end
end JSP960.CriticalQuery.FixedSample
