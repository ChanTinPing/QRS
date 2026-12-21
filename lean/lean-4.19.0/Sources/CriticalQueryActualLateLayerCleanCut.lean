module

public import CriticalQueryActualLateLayerArchive
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization FIFO
noncomputable section

theorem literal_layer_pop_generation_step {W : ℕ} (C : LayerOrdinalFIFO)
    (m : Fin (W+3)) (hN : C.queue.current≠[]) :
    let U := layerOrdinalStep C (some m)
    (U.queue.generation=C.queue.generation ∧
      U.queue.current.length+1=C.queue.current.length) ∨
    (U.queue.generation=C.queue.generation+1 ∧ C.queue.current.length=1 ∧ U.queue.next=[]) := by
  obtain ⟨x,xs,he⟩:=List.exists_cons_of_ne_nil hN
  cases xs
  · right
    simp [layerOrdinalStep,afterPop,he]
  · left
    simp [layerOrdinalStep,afterPop,he]

theorem literal_layer_width_le {W : ℕ} (B : ℕ) (h : List (IntegerAction W))
    (hW : literalLayerWidthGood B h) :
    (layerOrdinalFromCounts h).queue.current.length≤B := by
  cases h with
  | nil => simp [layerOrdinalFromCounts]
  | cons a h =>
    have hp := hW.2
    rw [active,List.length_append] at hp
    omega

theorem literal_layer_clean_older_cut {W : ℕ} (cap U : ℕ)
    (h : List (IntegerAction W)) (hGood : ordinalCountListGood cap h)
    (hWidth : literalLayerWidthGood U h)
    (g : ℕ) (hg : g≤(layerOrdinalFromCounts h).queue.generation) :
    ∃ newer older : List (IntegerAction W),h=newer++older ∧
      (layerOrdinalFromCounts older).queue.generation=g ∧
      (layerOrdinalFromCounts older).queue.next=[] ∧
      (∀ a∈newer,a≠none) ∧
      newer.length+(layerOrdinalFromCounts h).queue.current.length≤
        U*((layerOrdinalFromCounts h).queue.generation-g+1) := by
  induction h with
  | nil =>
    refine ⟨[],[],rfl,?_,rfl,?_,?_⟩
    · change g≤0 at hg
      exact (Nat.eq_zero_of_le_zero hg).symm
    · simp
    · simp [layerOrdinalFromCounts]
  | cons a h ih =>
    let Q := layerOrdinalFromCounts h
    let T := layerOrdinalFromCounts (a::h)
    have hTW : T.queue.current.length≤U := literal_layer_width_le U (a::h) hWidth
    cases a with
    | none =>
      have hg0 : g=0 := by simpa [layerOrdinalFromCounts,layerOrdinalStep,afterRestart] using hg
      refine ⟨[],none::h,rfl,?_,rfl,?_,?_⟩
      · simpa [layerOrdinalFromCounts,layerOrdinalStep,afterRestart] using hg0.symm
      · simp
      · change g≤T.queue.generation at hg
        change 0 + T.queue.current.length≤U*(T.queue.generation-g+1)
        have he : T.queue.generation=g := hg0.symm
        simp only [he,Nat.sub_self,Nat.zero_add,Nat.mul_one]
        exact hTW
    | some k =>
      have hGood' : ordinalCountActionGood (ordinalFromCounts h) cap (some k) := hGood.2
      have hS := (layer_ordinal_matches_flat_on_good cap h hGood.1).2
      have hn : Q.queue.current≠[] := by
        intro hh
        have ha : active Q.queue=(ordinalFromCounts h).queue := hS.1
        rw [(layer_ordinal_empty_iff Q).mpr ⟨hh,hS.2 hh⟩] at ha
        exact hGood'.1 ha.symm
      change g≤T.queue.generation at hg
      obtain ⟨hg1,hlen⟩|⟨hg2,hOldLen,hEmpty⟩:=literal_layer_pop_generation_step Q k hn
      · have hGe : T.queue.generation=Q.queue.generation := hg1
        have hg' : g≤Q.queue.generation := hg.trans_eq hGe
        obtain ⟨newer,older,hcut,hgen,hOld,hnon,hB⟩:=ih hGood.1 hWidth.1 hg'
        refine ⟨some k::newer,older,by rw [List.cons_append,hcut],hgen,hOld,?_,?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl|ha
          · exact Option.some_ne_none _
          · exact hnon a ha
        · change (some k::newer).length+T.queue.current.length≤U*(T.queue.generation-g+1)
          change T.queue.generation=Q.queue.generation at hg1
          change T.queue.current.length+1=Q.queue.current.length at hlen
          rw [hg1,List.length_cons]
          change newer.length+Q.queue.current.length≤U*(Q.queue.generation-g+1) at hB
          omega
      · change T.queue.generation=Q.queue.generation+1 at hg2
        change Q.queue.current.length=1 at hOldLen
        change T.queue.next=[] at hEmpty
        by_cases hg' : g≤Q.queue.generation
        · obtain ⟨newer,older,hcut,hgen,hOld,hnon,hB⟩:=ih hGood.1 hWidth.1 hg'
          refine ⟨some k::newer,older,by rw [List.cons_append,hcut],hgen,hOld,?_,?_⟩
          · intro a ha
            rcases List.mem_cons.mp ha with rfl|ha
            · exact Option.some_ne_none _
            · exact hnon a ha
          · change (some k::newer).length+T.queue.current.length≤U*(T.queue.generation-g+1)
            rw [List.length_cons,hg2]
            change newer.length+Q.queue.current.length≤U*(Q.queue.generation-g+1) at hB
            rw [hOldLen] at hB
            have hEq : Q.queue.generation+1-g+1=(Q.queue.generation-g+1)+1 := by omega
            rw [hEq,Nat.mul_add,mul_one]
            omega
        · have hgE : T.queue.generation=g := by omega
          refine ⟨[],some k::h,rfl,hgE,hEmpty,?_,?_⟩
          · simp
          · change 0+T.queue.current.length≤U*(T.queue.generation-g+1)
            simp only [hgE,Nat.sub_self,Nat.zero_add,Nat.mul_one]
            exact hTW

#print axioms literal_layer_clean_older_cut
end
end JSP960.CriticalQuery.FixedSample
