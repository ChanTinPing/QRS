module

public import TrueFourCycleNativeAttachmentPrefix
public import TrueFourCycleBirthColour
@[expose] public section

/-! Preplanting the two siblings of each retained ordinary birth
does not silently add an uncharged edge. In a clean transcript,
any ancestral support of newly retained labels is its own
induced host graph. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section

variable {m : ℕ}
def preplantRetainedSeen (L : BirthLog m) (chosen : Finset (Fin m)) : Finset ℕ :=
  L.initial∪chosen.image L.label

def preplantRetainedPairs (L : BirthLog m) (chosen : Finset (Fin m)) : Finset Edge :=
  L.seed∪(chosen×ˢ(Finset.univ : Finset Bool)).image (fun p=>L.bornEdge p.1 p.2)

theorem preplant_retained_exact_induced
    (L : BirthLog m) (chosen : Finset (Fin m))
    (hClean : L.extra=∅)
    (hParent : ∀ i∈chosen,∀ b : Bool,L.parent i b∈preplantRetainedSeen L chosen) :
    within (preplantRetainedSeen L chosen) L.host = preplantRetainedPairs L chosen := by
  classical
  have hV : preplantRetainedSeen L chosen⊆L.enrolled := by
    intro x hx
    rcases Finset.mem_union.mp hx with hi|hi
    · exact Finset.mem_union_left _ hi
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  ext e
  constructor
  · intro he
    obtain ⟨hH,h₁,h₂⟩ := Finset.mem_filter.mp he
    have hEn : e∈within L.enrolled L.host := Finset.mem_filter.mpr ⟨hH,hV h₁,hV h₂⟩
    rw [←L.enrolled_partition,hClean,Finset.union_empty] at hEn
    rcases Finset.mem_union.mp hEn with hs|hb
    · exact Finset.mem_union_left _ hs
    · obtain ⟨⟨i,b⟩,_,hEdge⟩ := Finset.mem_image.mp hb
      change L.bornEdge i b=e at hEdge
      have hi : L.label i∈preplantRetainedSeen L chosen := by
        have hl : L.label i∈edgeEnds e := by rw [←hEdge,BirthLog.bornEdge,edgeEnds_edge]; simp
        rcases Finset.mem_insert.mp hl with h1|hl
        · exact h1.symm ▸ h₁
        · exact (Finset.mem_singleton.mp hl).symm ▸ h₂
      have hIn : i∈chosen := by
        rcases Finset.mem_union.mp hi with hn|hm
        · exact (Nat.ne_of_gt (L.freshRank i) (L.initRank _ hn)).elim
        · obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hm
          exact (L.labelInj he) ▸ hj
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(i,b),Finset.mem_product.mpr ⟨hIn,Finset.mem_univ _⟩,hEdge⟩)
  · intro he
    rcases Finset.mem_union.mp he with hs|hb
    · obtain ⟨heG,he₁,he₂⟩ := Finset.mem_filter.mp (L.seedWithin hs)
      exact Finset.mem_filter.mpr ⟨heG,Finset.mem_union_left _ he₁,Finset.mem_union_left _ he₂⟩
    · obtain ⟨⟨i,b⟩,hi,rfl⟩ := Finset.mem_image.mp hb
      have hChoice := (Finset.mem_product.mp hi).1
      have he : L.bornEdge i b∈L.host :=
        (Finset.mem_filter.mp (L.ordinaryWithin (L.bornEdge_ordinary i b))).1
      have hL : L.label i∈preplantRetainedSeen L chosen :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,hChoice,rfl⟩)
      have hp := hParent i hChoice b
      refine Finset.mem_filter.mpr ⟨he,?_⟩
      change (edge (L.label i) (L.parent i b)).1∈_ ∧ (edge (L.label i) (L.parent i b)).2∈_
      rcases le_total (L.label i) (L.parent i b) with hx|hy
      · rw [edge_of_le hx]
        exact ⟨hL,hp⟩
      · rw [edge_comm,edge_of_le hy]
        exact ⟨hp,hL⟩

end
end JSP960.TrueFourCycle

