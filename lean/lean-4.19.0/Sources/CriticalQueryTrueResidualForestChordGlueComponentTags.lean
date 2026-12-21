module

public import CriticalQueryTrueResidualForestChordGraphSpanning
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset
open scoped Classical
noncomputable section
variable {I V : Type*} [DecidableEq I] [DecidableEq V]

/-- Glue component schedules by the component of the physical piece.
No two components ever use the same target coordinate. -/
theorem forest_chord_glue_component_tags (U : Finset V) (S : Finset I)
    (root : V→V) (component : V→I) (rank : V→ℕ) (F : Finset (V×V))
    (a : I→V→Option V) (levels : I→V→ℕ) (late : I→V→Bool)
    (hCover : ∀ j∈U,component (root j)∈S)
    (hLocal : ∀ c∈S,∀ j i,a c j=some i →
      component (root j)=c ∧ component (root i)=c ∧ i∈U ∧ j∈U ∧
      ((i,j)∈F ∨ (j,i)∈F) ∧
      (levels c (root i)<levels c (root j) ∨
        (levels c (root i)=levels c (root j) ∧
          (rank i<rank j ∨ (rank i=rank j ∧ late c i=false ∧ late c j=true))))) :
    ∃ tag : V→Option V, ∃ lev tie : V→ℕ,
      (U.filter (fun j=>(tag j).isSome)).card=
        ∑ c∈S,(U.filter (fun j=>(a c j).isSome)).card ∧
      (∀ j i,tag j=some i → i∈U ∧ j∈U ∧ ((i,j)∈F ∨ (j,i)∈F) ∧
        (lev (root i)<lev (root j) ∨ (lev (root i)=lev (root j) ∧ tie i<tie j))) ∧
      ∀ i j,rank i<rank j → tie i<tie j := by
  classical
  let tag := fun j=>if component (root j)∈S then a (component (root j)) j else none
  let lev := fun r=>levels (component r) r
  let tie := fun v=>2*rank v+(if late (component (root v)) v then 1 else 0)
  let W := fun c=>U.filter (fun j=>(a c j).isSome)
  have hFiber : (U.filter (fun j=>(tag j).isSome))=S.biUnion W := by
    ext j
    constructor
    · intro h
      obtain ⟨hj,ht⟩:=mem_filter.mp h
      exact mem_biUnion.mpr ⟨component (root j),hCover j hj,mem_filter.mpr ⟨hj,by
        simpa [tag,hCover j hj] using ht⟩⟩
    · intro h
      obtain ⟨c,hc,hj⟩:=mem_biUnion.mp h
      obtain ⟨hj,hv⟩:=mem_filter.mp hj
      obtain ⟨i,hi⟩:=Option.isSome_iff_exists.mp hv
      have hC := (hLocal c hc j i hi).1
      exact mem_filter.mpr ⟨hj,by simp [tag,hC,hc,hi]⟩
  refine ⟨tag,lev,tie,?_,?_,?_⟩
  · rw [hFiber,card_biUnion]
    intro c hc d hd hn
    apply disjoint_left.mpr
    intro j hj hj'
    obtain ⟨i,hi⟩:=Option.isSome_iff_exists.mp (mem_filter.mp hj).2
    obtain ⟨k,hk⟩:=Option.isSome_iff_exists.mp (mem_filter.mp hj').2
    exact hn ((hLocal c hc j i hi).1.symm.trans (hLocal d hd j k hk).1)
  · intro j i h
    unfold tag at h
    split at h
    · rename_i hc
      obtain ⟨hJ,hI,hi,hj,hF,hO⟩:=hLocal _ hc j i h
      refine ⟨hi,hj,hF,?_⟩
      unfold lev tie
      rw [hI]
      rcases hO with hO|⟨hO,h2⟩
      · exact Or.inl hO
      · apply Or.inr
        refine ⟨hO,?_⟩
        rcases h2 with ht|⟨ht,hF,hT⟩
        · split <;> split <;> omega
        · simp [hF,hT,ht]
    · contradiction
  · intro i j h
    unfold tie
    split <;> split <;> omega
end
end JSP960.CriticalQuery.FixedSample
