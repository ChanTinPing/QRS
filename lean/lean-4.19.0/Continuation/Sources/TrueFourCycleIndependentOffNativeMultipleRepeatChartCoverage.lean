module

public import TrueFourCycleIndependentOffNativeMultipleRepeatPaintedDefect
public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualRepeatSector
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Every actual selected positive birth label appears in the paid
reindexed trace and conversely. No extra physical sites are added
by the default value of the reindexing array. -/
theorem off_native_reindexed_trace_full_paint
    (L : List Offer) (F : List (Edge×ℕ)) (Z : List ℕ) (φ : ℕ→ℕ)
    (_hLen : F.length=L.length)
    (hZ : ∀ i,i∈Z ↔ i<L.length)
    (hRecord : ∀ (i : ℕ) (t : Offer),L[i]?=some t→∃ z : Edge×ℕ,F[i]?=some z ∧ z.2=φ t.c) :
    ((degreeGateReindexTrace F Z).map Prod.snd).toFinset =
      (L.toFinset.image Offer.c).image φ := by
  classical
  ext y
  simp only [degreeGateReindexTrace,List.mem_toFinset,List.map_map,
    Finset.mem_image,List.mem_map,Function.comp_apply]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have hiL := (hZ i).mp hi
    obtain ⟨z,hz,hPaint⟩ := hRecord i L[i] (List.getElem?_eq_getElem hiL)
    rw [hz]
    exact ⟨L[i].c,⟨L[i],List.getElem_mem hiL,rfl⟩,hPaint.symm⟩
  · rintro ⟨v,⟨t,ht,rfl⟩,rfl⟩
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ht
    obtain ⟨z,hz,hPaint⟩ := hRecord i t hi
    have hiL : i<L.length := (List.getElem?_eq_some_iff.mp hi).choose
    refine ⟨i,(hZ i).mpr hiL,?_⟩
    rw [hz]
    exact hPaint

/-- Literal chart cover: the two root labels and exactly the
selected reindexed birth labels paint the full positive support.
Obtained from the formal chart, not an added stochastic premise. -/
theorem off_native_reindexed_chart_support_paint
    (C : DegreeGateCoverChart) (hs : DegreeGateTreeChart C)
    (T : Finset Offer) (hT : degreeGateTyped C T) (e f : Edge) (he : e∈C.graph) (hf : f∈C.graph)
    (k : ℕ) (hk : ∀ i<k,DegreeGateSharedIndex (degreeGateResourceAddress C hs e he)
      (degreeGateResourceAddress C hs f hf) i)
    (q : ℕ) (R : Finset ℕ) :
    let X := degreeGateAncestralBirths C hs e he
    let Y := degreeGateAncestralBirths C hs f hf
    let V := degreeGateResourceAddress C hs e he
    let W := degreeGateResourceAddress C hs f hf
    let n := V.length+(W.length-k)
    let Z := degreeGateRepeatSchedule n q R
    let F := degreeGatePhysicalForkMergedTrace (C.φ 0,C.φ 1) V W k
    q<n → R⊆range n → DegreeGateAncestral (X.toFinset∪Y.toFinset) →
    insert (C.φ 0) (insert (C.φ 1) ((degreeGateReindexTrace F Z).map Prod.snd).toFinset) =
      (degreeGateEdgeVertices (degreeGatePositiveSupport (X.toFinset∪Y.toFinset))).image C.φ := by
  intro X Y V W n Z F hq hR hA
  let L := X++Y.drop k
  have hLenV : V.length=X.length := degree_gate_chart_word_length C hs T hT e he
  have hLenW : W.length=Y.length := degree_gate_chart_word_length C hs T hT f hf
  have hLL : L.length=n := by simp [L,n,hLenV,hLenW]
  have hFL : F.length=L.length := by
    simp [F,L,degreeGatePhysicalForkMergedTrace,degreeGateRealWordTrace,
      degree_gate_oriented_trace_length,hLenV,hLenW]
  have hZ : ∀ i,i∈Z ↔ i<L.length := by
    intro i
    rw [hLL]
    exact degree_gate_repeat_schedule_mem _ _ _ hq hR i
  have hRec (i : ℕ) (t : Offer) (ht : L[i]?=some t) : ∃ z : Edge×ℕ,F[i]?=some z ∧ z.2=C.φ t.c := by
    obtain ⟨z,hz,hφ,_⟩ := degree_gate_chart_merged_record C hs T hT e f he hf k i t ht
    exact ⟨z,hz,hφ⟩
  rw [off_native_reindexed_trace_full_paint L F Z C.φ hFL hZ hRec,
    degree_gate_chart_merged_toFinset C hs e f he hf k hk,
    degree_gate_ancestral_vertices_eq _ hA]
  simp only [Finset.image_insert,X,Y]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
