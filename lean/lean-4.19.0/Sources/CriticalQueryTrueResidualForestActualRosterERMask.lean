module

public import CriticalQueryTrueResidualForestActualRosterERClosed
public import CriticalQueryActualLateNativeForestSplice
@[expose] public section
namespace JSP960.CriticalQuery.Predictable
open Finset SimpleGraph FixedSample Reference Poissonization
open scoped Classical
noncomputable section

def forestRosterMaskEquiv (r : ℕ) (C : NativeLabelledCycleBlock r) :
    ↥((univ : Finset (Fin r)) \ C.1) ≃ nativeForestPositions r C where
  toFun x := ⟨x.val,(mem_sdiff.mp x.property).2⟩
  invFun x := ⟨x.val,mem_sdiff.mpr ⟨mem_univ _,x.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def forestRosterMaskTransport (r : ℕ) (C : NativeLabelledCycleBlock r)
    (s : Finset (↥((univ : Finset (Fin r)) \ C.1)×↥((univ : Finset (Fin r)) \ C.1))) :
    Finset (nativeForestPositions r C×nativeForestPositions r C) :=
  s.map ((forestRosterMaskEquiv r C).prodCongr (forestRosterMaskEquiv r C)).toEmbedding

theorem forest_roster_mask_transport_read (r : ℕ) (C : NativeLabelledCycleBlock r)
    (x : Finset (Fin r)→Bool) :
    forestRosterMaskTransport r C (forestRosterDirected (univ\C.1) (fun e=>x e.val)) =
      nativeMaskedForestRead r C
        (literalInducedPairs (referenceRosterGraph (univ : Finset (Fin r)) x) univ) := by
  let U := (univ : Finset (Fin r))\C.1
  ext ⟨a,b⟩
  have ha : a.val∈U := mem_sdiff.mpr ⟨mem_univ _,a.property⟩
  have hb : b.val∈U := mem_sdiff.mpr ⟨mem_univ _,b.property⟩
  by_cases hab : a.val=b.val
  · simp [forestRosterMaskTransport,forestRosterMaskEquiv,forestRosterDirected,forestRosterBitGraph,
      nativeMaskedForestRead,literalInducedPairs,referenceRosterGraph,nativeExtendRosterEdgeBits,hab]
  · have he : ({a.val,b.val}:Finset (Fin r))∈U.powersetCard 2 :=
      mem_powersetCard.mpr ⟨by simp [insert_subset,ha,hb],by simp [hab]⟩
    simp [forestRosterMaskTransport,forestRosterMaskEquiv,forestRosterDirected,forestRosterBitGraph,
      nativeMaskedForestRead,literalInducedPairs,referenceRosterGraph,nativeExtendRosterEdgeBits,ha,hb,hab,he,U,a.property,b.property,insert_subset]
    congr 1
    ext u
    simp

#print axioms forest_roster_mask_transport_read
end
end JSP960.CriticalQuery.Predictable
