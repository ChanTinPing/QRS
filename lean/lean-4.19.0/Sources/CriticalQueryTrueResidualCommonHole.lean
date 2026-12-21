module

public import CriticalQueryTrueResidualHole
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset FIFO
noncomputable section
variable {V : Type*} [DecidableEq V]

def residualClosedHole (G : SimpleGraph V) [DecidableRel G.Adj] (R P : Finset V) : Finset V :=
  R\(P∪neighborUnion G R P)

theorem residual_neighborUnion_union (G : SimpleGraph V) [DecidableRel G.Adj]
    (R P Q : Finset V) :
    neighborUnion G R (P∪Q)=neighborUnion G R P∪neighborUnion G R Q := by
  ext x
  simp only [neighborUnion,mem_biUnion,mem_union]
  constructor
  · rintro ⟨y,hy,hA⟩
    exact hy.elim (fun H=>Or.inl ⟨y,H,hA⟩) (fun H=>Or.inr ⟨y,H,hA⟩)
  · rintro (⟨y,hy,hA⟩|⟨y,hy,hA⟩)
    · exact ⟨y,Or.inl hy,hA⟩
    · exact ⟨y,Or.inr hy,hA⟩

/-- For the finite conditional forest switch, the late removed part
does not introduce an extra exclusion on candidate local embeddings.
Once all exterior labels are fixed, the common hole is exactly the
closed-neighborhood hole of the original sample's exterior assignment. -/
theorem residual_common_hole_after_external_labels (G : SimpleGraph V) [DecidableRel G.Adj]
    (R P Q : Finset V) :
    residualClosedHole G R P\(Q∪neighborUnion G R Q)=residualClosedHole G R (P∪Q) := by
  rw [residualClosedHole,residualClosedHole,residual_neighborUnion_union]
  ext x
  simp only [mem_sdiff,mem_union]
  tauto

theorem mem_residualClosedHole_iff (G : SimpleGraph V) [DecidableRel G.Adj]
    (R P : Finset V) (x : V) :
    x∈residualClosedHole G R P ↔ x∈R∧x∉P∧∀ y∈P,¬G.Adj x y := by
  simp only [residualClosedHole,mem_sdiff,mem_union,neighborUnion,mem_biUnion,hostHits,mem_filter]
  constructor
  · rintro ⟨hx,he⟩
    exact ⟨hx,fun H=>he (Or.inl H),fun y hy hxy=>he (Or.inr ⟨y,hy,hx,hxy.symm⟩)⟩
  · rintro ⟨hx,hP,hE⟩
    refine ⟨hx,?_⟩
    rintro (hh|⟨y,hy,_,hxy⟩)
    · exact hP hh
    · exact hE y hy hxy.symm

/-- At any actual empty cut and fixed feasible outer remainder labels,
membership of every local candidate has precisely the original exterior
closed-neighborhood test; no annealed or independence assertion occurs. -/
theorem trueFIFO_empty_common_hole (G : SimpleGraph V) [DecidableRel G.Adj]
    (R S : Finset V) (hS : S⊆R) {F : LiveState V} {ys : List (Observation V)}
    (h : TrueBFSRun G S (initialState R) ys F) (hEmpty : active F.queue=[])
    (Q : Finset V) :
    F.unseen\(Q∪neighborUnion G R Q)=residualClosedHole G R (F.processed∪Q) := by
  obtain ⟨hU,_,_⟩ := trueFIFO_empty_closed_hole G R S hS h hEmpty
  rw [hU]
  exact residual_common_hole_after_external_labels G R F.processed Q

end
end JSP960.CriticalQuery.FixedSample
