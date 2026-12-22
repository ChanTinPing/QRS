module

public import TrueFourCyclePhysicalPivotCutoff
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
@[expose] public section

/-! An iid raw array bound uniform over every deterministic or adaptive
choice of one replica per type. It does not union over all hybrids. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline MeasureTheory Set
open scoped ENNReal
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def replicaOfferAdj {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S) {Q : Type*}
    (a b : Fin d × Q) : Prop := OfferAdj (label a.1).val (label b.1).val

private theorem replica_neighbors_card {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S)
    {Q : Type*} [Fintype Q] (B : ℕ)
    (h : ∀ e : Edge, (incidence S e).card ≤ B) (a : Fin d × Q) :
    (adjNeighborhood (replicaOfferAdj label) a).card ≤ Fintype.card Q * (3*B) := by
  classical
  let I : Finset (Fin d) := Finset.univ.filter
    (fun b => OfferAdj (label a.1).val (label b).val)
  have hN : adjNeighborhood (replicaOfferAdj label) a = I.product (Finset.univ : Finset Q) := by
    ext b
    simp [adjNeighborhood,replicaOfferAdj,I]
  have hCard : (I.product (Finset.univ : Finset Q)).card = I.card * Fintype.card Q :=
    (Finset.card_product I (Finset.univ : Finset Q)).trans (by rw [Finset.card_univ])
  rw [hN,hCard,mul_comm (Fintype.card Q)]
  let imageLabel (i : Fin d) : Offer := (label i).val
  have injLabel : Function.Injective imageLabel :=
    Subtype.val_injective.comp label.injective
  have hs : I.image imageLabel ⊆
      (faceEdges (label a.1).val).biUnion (fun e => incidence S e) := by
    intro T hT
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨e,ha,he⟩ := (Finset.mem_filter.mp hb).2
    exact Finset.mem_biUnion.mpr ⟨e,ha,Finset.mem_filter.mpr ⟨(label b).property,he⟩⟩
  have hb : I.card ≤ 3*B := calc
    _ = (I.image imageLabel).card := (Finset.card_image_of_injective _ injLabel).symm
    _ ≤ _ := Finset.card_le_card hs
    _ ≤ ∑ e ∈ faceEdges (label a.1).val, (incidence S e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ faceEdges (label a.1).val, B := Finset.sum_le_sum fun e _ => h e
    _ = _ := by simp [faceEdges_card,mul_comm]
  exact Nat.mul_le_mul_right _ hb

/-- Explicit good event on iid replica slots, simultaneously valid for
all choices of a slot per type, including a choice depending on the full tape. -/
def replicaLongWalk {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S) {Q : Type*}
    (l : ℕ) (x : Fin d × Q → ℝ) : Prop :=
  ∃ ls : List (Fin d × Q), ls.length = l ∧ ls.IsChain (replicaOfferAdj label) ∧
    ls.Pairwise (fun a b => x b < x a)

theorem rawOfferWalk_le_replicaLongWalk {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S)
    {Q : Type*} (x : Fin d × Q → ℝ) (slot : Fin d → Q) (l : ℕ)
    (h : rawOfferWalkWithin S (queryClock label (fun i => x (i,slot i))) l) :
    replicaLongWalk label l x := by
  classical
  obtain ⟨ls,hLen,hMem,hChain,hTime⟩ := h
  let key (T : {T // T ∈ ls}) : Fin d × Q :=
    (label.symm ⟨T.val,hMem T.val T.property⟩,slot (label.symm ⟨T.val,hMem T.val T.property⟩))
  have hkey (T : {T // T ∈ ls}) : (label (key T).1).val = T.val := by simp [key]
  have htime (T : {T // T ∈ ls}) :
      queryClock label (fun i => x (i,slot i)) T.val = x (key T) := by
    simp [key,queryClock,rosterClock,hMem T.val T.property]
  refine ⟨ls.attach.map key,by simpa only [List.length_map,List.length_attach],?_ ,?_⟩
  · rw [List.isChain_map]
    simp only [replicaOfferAdj,hkey]
    rw [← List.attach_map_subtype_val ls,List.isChain_map] at hChain
    exact hChain
  · rw [List.pairwise_map]
    simp_rw [← htime]
    rw [← List.attach_map_subtype_val ls,List.pairwise_map] at hTime
    exact hTime

theorem replicaLongWalk_mass {d : ℕ} {S : Finset Offer} (label : Fin d ≃ S)
    {Q : Type*} [Fintype Q] [Nonempty Q] (B l : ℕ) (hB : 0 < B) (hl : 0 < l)
    (h : ∀ e : Edge, (incidence S e).card ≤ B)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    PriorityClockLaw.clockMeasure μ {x : Fin d × Q → ℝ | replicaLongWalk label l x} ≤
      (((d * Fintype.card Q) * (Fintype.card Q * (3*B))^l : ℕ) : ℝ≥0∞) *
        (l.factorial : ℝ≥0∞)⁻¹ := by
  have hcQ : 0 < Fintype.card Q := Fintype.card_pos
  simpa only [replicaLongWalk,Fintype.card_prod,Fintype.card_fin] using
    raw_adjacency_walk_mass μ (replicaOfferAdj label) (Nat.mul_pos hcQ (by omega))
      (replica_neighbors_card label B h) l hl

end
end JSP960.TrueFourCycle

