module

public import TrueFourCycleThinNestedAbsoluteBill
public import TrueFourCycleThinOriginalClassification
public import TrueFourCycleLongInjectiveNativeMiddleCell
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem off_thin_native_cell_positive_count
    (N d l r k : ℕ) (G : Graph) (z : DegreeGateHostMarkedObject)
    (hz : z∈degreeGateNativeMarkedSector N d l r k G) :
    degreeGateNativePositiveCount N d G z=l+(r-k) := by
  obtain ⟨hm,hn,hl,hr,hk⟩ := longInjective_native_sector_unpack N d l r k G z hz
  have hK := longInjective_common_count_unique _ _ hk
  have hCut := longInjective_common_count_spec z.2.1.1 z.2.1.2
  rw [hK] at hCut
  unfold degreeGateNativePositiveCount
  rw [degree_gate_actual_fork_exact_card _ _ _ _ _ _ hm hn k hCut.1 hCut.2.1 hk,hl,hr]

private theorem off_thin_native_cell_words_distinct
    (N d l r k : ℕ) (G : Graph) (z : DegreeGateHostMarkedObject)
    (hz : z∈degreeGateNativeMarkedSector N d l r k G) :
    z.2.1.1≠z.2.1.2 := by
  obtain ⟨e,_,he⟩ := mem_biUnion.mp hz
  obtain ⟨⟨m,n⟩,hmn,rfl⟩ := mem_image.mp he
  have H := (mem_filter.mp hmn).2
  exact fun h=>H.1 (Prod.ext h H.2.1)

private theorem off_thin_nested_raw_iff (z : DegreeGateHostMarkedObject)
    (hNe : z.2.1.1≠z.2.1.2) :
    (¬offShortTrueNonnested z.2.2 z.2.1.1 z.2.1.2) ↔
      (∃ f R,z.2.1.2=z.2.1.1++(z.2.2,f)::R) ∨
      (∃ f R,z.2.1.1=z.2.1.2++(z.2.2,f)::R) := by
  have h (W V : DegreeGateWord) (hWV : W≠V) :
      DegreeGateClockCone (W,z.2.2) (V,z.2.2) ↔
        ∃ f R,V=W++(z.2.2,f)::R := by
    unfold DegreeGateClockCone DegreeGateStrictCone
    constructor
    · rintro (he|⟨f,R,hp⟩)
      · exact (hWV (congrArg Prod.fst he)).elim
      · exact ⟨f,R,by simpa only [List.append_assoc,List.singleton_append] using hp.symm⟩
    · rintro ⟨f,R,hp⟩
      exact Or.inr ⟨f,R,by simpa only [List.append_assoc,List.singleton_append] using hp.symm⟩
  rw [offShortTrueNonnested,h _ _ hNe,h _ _ hNe.symm,←not_or,not_not]

/-- The retained nested bank has exactly the original nested marks
whose distinct positive births fit in the retained interval. -/
theorem off_thin_native_nested_retained_iff
    (N d J : ℕ) (G : Graph) (z : DegreeGateHostMarkedObject)
    (h : z∈degreeGateNativeMarkedSector N d z.2.1.1.length z.2.1.2.length
      (longInjectiveCommonCount z) G) :
    z∈offThinNestedBank N d J G ↔
      (¬offShortTrueNonnested z.2.2 z.2.1.1 z.2.1.2) ∧
        degreeGateNativePositiveCount N d G z≤J := by
  let A := offThinNestedLeftBank N d J G
  let W := z.2.1.1
  let V := z.2.1.2
  let τ := z.2.2
  let k := longInjectiveCommonCount z
  have h₀ : z∈degreeGateNativeMarkedSector N d W.length V.length k G := h
  have hCount := off_thin_native_cell_positive_count N d W.length V.length k G z h₀
  rw [off_thin_nested_raw_iff z (off_thin_native_cell_words_distinct _ _ _ _ _ _ _ h₀)]
  change z∈A∪A.map offNativeSwapMarks.toEmbedding ↔ _
  constructor
  · intro hz
    rcases mem_union.mp hz with hz|hz
    · obtain ⟨r,hr,hR⟩ := mem_biUnion.mp hz
      obtain ⟨l,hl,hm⟩ := mem_biUnion.mp hR
      obtain ⟨hNative,f,R,hF⟩ := mem_filter.mp hm
      have hC := off_thin_native_cell_positive_count N d l r l G z hNative
      exact ⟨Or.inl ⟨f,R,hF⟩,by rw [hC]; have := mem_range.mp hr; have := mem_range.mp hl; omega⟩
    · obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
      obtain ⟨r,hr,hu⟩ := mem_biUnion.mp hu
      obtain ⟨l,_,hu⟩ := mem_biUnion.mp hu
      obtain ⟨hNative,f,R,hF⟩ := mem_filter.mp hu
      have hC := off_thin_native_cell_positive_count N d r l l G (offNativeSwapMarks.toEmbedding u)
        (off_native_swap_cell_mem N d l r l G u hNative)
      exact ⟨Or.inr ⟨f,R,hF⟩,by rw [hC,Nat.sub_self,add_zero]; exact Nat.le_of_lt_succ (mem_range.mp hr)⟩
  · rintro ⟨⟨f,R,hF⟩|⟨f,R,hF⟩,hJ⟩
    · have hk : k=W.length := longInjective_common_count_unique W V
        (off_native_nested_left_shared_index W V ⟨τ,f,R,hF⟩)
      have hLen : W.length<V.length := by
        change V=W++(τ,f)::R at hF
        rw [hF,List.length_append,List.length_cons]
        omega
      rw [hk] at hCount h₀
      have hb : V.length<J+1 := by omega
      exact mem_union_left _ (mem_biUnion.mpr ⟨V.length,mem_range.mpr hb,
        mem_biUnion.mpr ⟨W.length,mem_range.mpr hLen,mem_filter.mpr ⟨h₀,f,R,hF⟩⟩⟩)
    · have hk : k=V.length := by
        unfold k longInjectiveCommonCount
        rw [longInjective_common_count_swap W V]
        exact longInjective_common_count_unique V W (off_native_nested_left_shared_index V W ⟨τ,f,R,hF⟩)
      have hLen : V.length<W.length := by
        change W=V++(τ,f)::R at hF
        rw [hF,List.length_append,List.length_cons]
        omega
      rw [hk,Nat.sub_self,add_zero] at hCount
      rw [hk] at h₀
      have hb : W.length<J+1 := by omega
      have hs := off_native_swap_cell_mem N d W.length V.length V.length G z h₀
      have hm : offNativeSwapMarks z∈A := mem_biUnion.mpr ⟨W.length,mem_range.mpr hb,
        mem_biUnion.mpr ⟨V.length,mem_range.mpr hLen,mem_filter.mpr ⟨hs,f,R,hF⟩⟩⟩
      exact mem_union_right _ (mem_map.mpr ⟨offNativeSwapMarks z,hm,by rcases z with ⟨_,⟨_,_⟩,_⟩; rfl⟩)

#print axioms off_thin_native_nested_retained_iff
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
