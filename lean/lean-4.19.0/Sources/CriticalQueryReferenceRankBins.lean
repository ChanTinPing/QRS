module

public import CriticalQueryReferenceCommonOracleBridge
public import CriticalQueryVisibleRankBins
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable FixedSample
noncomputable section
variable {V : Type*} [DecidableEq V]

def referenceRankBin (J B : ℕ) (s : RefFIFOState V)
    (z : ↥(s.queue.tail.toFinset)) : Fin (J+1) :=
  rankBin J B s.queue.tail z.val

theorem reference_old_rank_slot_size (J B : ℕ) (hB : 0<B) (s : RefFIFOState V)
    (hN : s.queue.Nodup) (hWidth : s.queue.tail.length≤(J+1)*B) (j : Fin (J+1)) :
    referenceSlotSize (referenceRankBin J B s) j=(rankBinSize B (s.queue.length-1) j:ℝ) := by
  classical
  let L := s.queue.tail
  let T := (univ : Finset (↥L.toFinset)).filter (fun z => referenceRankBin J B s z=j)
  let e : (↥L.toFinset) ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have hN' : L.Nodup := hN.sublist (List.tail_sublist _)
  have hMap : T.map e=colorClass (rankBin J B L) L.toFinset j := by
    ext z
    constructor
    · intro hz
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
      exact mem_filter.mpr ⟨u.prop,(mem_filter.mp hu).2⟩
    · intro hz
      obtain ⟨hzL,hj⟩ := mem_filter.mp hz
      exact mem_map.mpr ⟨⟨z,hzL⟩,mem_filter.mpr ⟨mem_univ _,hj⟩,rfl⟩
  have hParts := rankBinPart_exact_color B hB L hN' hWidth j
  have hCard : T.card=(rankBinPart B L j).length := by
    rw [←card_map e,hMap,←hParts,List.toFinset_card_of_nodup (rankBinPart_nodup B L j hN')]
  change (T.card:ℝ)=_
  rw [hCard,rankBinPart_length]
  simp [L]

end
end JSP960.CriticalQuery.Reference
