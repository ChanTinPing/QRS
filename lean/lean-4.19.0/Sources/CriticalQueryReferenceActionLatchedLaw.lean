module

public import CriticalQueryReferenceActionLatch
@[expose] public section

namespace JSP960.CriticalQuery.Reference
open Finset Predictable
noncomputable section
variable {V : Type*} [DecidableEq V]

theorem referenceActionFineKernel_eq_of_coordinates
    (R : Finset V) (g : ℕ×ℕ→Prop) (J B W : ℕ) (hB : 0<B) (hBW : W≤(J+1)*B)
    (q : ℝ) (hp : 0≤q) (hq : q≤1) (s t : RefFIFOState V)
    (hS : RefFIFOBatchClean R s) (hT : RefFIFOBatchClean R t)
    (hs : g (referenceActionCoordinates s)) (ht : g (referenceActionCoordinates t))
    (hS' : s.processed.card<R.card) (hT' : t.processed.card<R.card)
    (hWidth : s.queue.length≤W)
    (hEq : referenceActionCoordinates s=referenceActionCoordinates t) :
    referenceActionFineKernel R (g ∘ referenceActionCoordinates) W q hp hq (referenceRankBin J B) s=
      referenceActionFineKernel R (g ∘ referenceActionCoordinates) W q hp hq (referenceRankBin J B) t := by
  classical
  have hSl : s.queue.length=t.queue.length := congrArg Prod.fst hEq
  have hF : s.found.card=t.found.card := congrArg Prod.snd hEq
  have hRem : (R\s.found).card=(R\t.found).card := by rw [card_sdiff_of_subset hS.found,card_sdiff_of_subset hT.found,hF]
  have hAs : (g ∘ referenceActionCoordinates) s ∧ s.processed.card<R.card := ⟨hs,hS'⟩
  have hAt : (g ∘ referenceActionCoordinates) t ∧ t.processed.card<R.card := ⟨ht,hT'⟩
  cases hSQ : s.queue with
  | nil =>
    have hTQ : t.queue=[] := List.length_eq_zero_iff.mp (hSl.symm.trans (by simp [hSQ]))
    simp [referenceActionFineKernel,hAs,hAt,hSQ,hTQ]
  | cons v L =>
    have hTQ : t.queue≠[] := by intro h; simp [hSQ,h] at hSl
    obtain ⟨w,K,hTK⟩ := List.exists_cons_of_ne_nil hTQ
    simp only [referenceActionFineKernel,hAs,hAt,hSQ,hTK,List.head?_cons]

    rw [hRem]
    apply congrArg (fun L => mapLaw L some)
    apply reference_report_only_slot_sizes _ _
    intro j
    have hLs : s.queue.tail.length≤(J+1)*B := by
      simp only [List.length_tail]
      exact (Nat.sub_le ..).trans (hWidth.trans hBW)
    have hLt : t.queue.tail.length≤(J+1)*B := by simpa only [List.length_tail,←hSl] using hLs
    rw [reference_old_rank_slot_size J B hB s hS.nodup hLs,
      reference_old_rank_slot_size J B hB t hT.nodup hLt,hSl]

end
end JSP960.CriticalQuery.Reference
