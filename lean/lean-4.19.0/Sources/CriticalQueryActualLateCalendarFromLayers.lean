module

public import CriticalQueryActualLateWholeRawTV
public import CriticalQueryActualLateLayerCleanCut
public import CriticalQueryActualStencilWholeProduct
@[expose] public section

namespace JSP960.CriticalQuery.Predictable
open Finset FixedSample Poissonization
noncomputable section

theorem frozen_history_append_split {C : Type*} (n m : ℕ) (h : List C)
    (c : Path C n) (a : Path C m) :
    finalHistory (m+n) h (appendFrozenTape m n c a)=
      finalHistory m (finalHistory n h c) a := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih => exact ih (c.1::h) c.2

theorem frozen_history_under_cast {C : Type*} {i j : ℕ} (h : i=j) (p : Path C i) :
    finalHistory j [] (h ▸ p)=finalHistory i [] p := by cases h; rfl

/-- The start of the clean past layer selects a deterministic earlier
calendar window. No past host labels enter this choice. -/
theorem frozen_raw_calendar_of_count_list_split {C : Type*} {k : ℕ} (p : Path C k)
    (older newer : List C) (h : finalHistory k [] p=newer++older) :
    ∃ D : FrozenRawCalendarCut p,D.early=older.length ∧ D.recent=newer.length ∧
      finalHistory D.early [] D.older=older ∧ finalHistory D.recent [] D.window=newer := by
  have hl : newer.length+older.length=k := by
    have hh := congrArg List.length h
    simp only [length_finalHistory_ordinal,List.length_nil,zero_add,List.length_append] at hh
    exact hh.symm
  let enter : Path C (newer.length+older.length) := hl.symm ▸ p
  let e := frozenTapeAppendEquiv (X:=C) newer.length older.length
  let z := e.symm enter
  have hz : appendFrozenTape newer.length older.length z.1 z.2=enter := e.apply_symm_apply enter
  have hC : ∀ {i j : ℕ} (hh : i=j) (w : Path C j), hh ▸ (hh.symm ▸ w)=w := by
    intro i j hh w; cases hh; rfl
  refine ⟨⟨older.length,newer.length,z.1,z.2,hl,?_⟩,rfl,rfl,?_⟩
  · rw [hz]
    exact hC hl p
  · have ha : finalHistory newer.length [] z.2++finalHistory older.length [] z.1=newer++older := by
      rw [←finalHistory_append_old newer.length [] (finalHistory older.length [] z.1) z.2]
      rw [List.nil_append,←frozen_history_append_split,hz]
      exact (frozen_history_under_cast hl.symm p).trans h
    have hLen : (finalHistory newer.length [] z.2).length=newer.length := by
      simp [length_finalHistory_ordinal]
    have hh := List.append_inj ha hLen
    exact ⟨hh.2,hh.1⟩

end
end JSP960.CriticalQuery.Predictable

namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable FIFO
noncomputable section

theorem literal_raw_calendar_clean_layer_split {W k : ℕ} (cap U : ℕ)
    (p : Path (IntegerAction W) k) (hGood : ordinalCountListGood cap (finalHistory k [] p))
    (hWidth : literalLayerWidthGood U (finalHistory k [] p))
    (g : ℕ) (hg : g≤(layerOrdinalFromCounts (finalHistory k [] p)).queue.generation) :
    ∃ D : FrozenRawCalendarCut p,
      (layerOrdinalFromCounts (finalHistory D.early [] D.older)).queue.generation=g ∧
      (layerOrdinalFromCounts (finalHistory D.early [] D.older)).queue.next=[] ∧
      (∀ a∈finalHistory D.recent [] D.window,a≠none) ∧
      D.recent+(layerOrdinalFromCounts (finalHistory k [] p)).queue.current.length≤
        U*((layerOrdinalFromCounts (finalHistory k [] p)).queue.generation-g+1) := by
  obtain ⟨newer,older,he,hG,hE,hN,hB⟩:=literal_layer_clean_older_cut cap U
    (finalHistory k [] p) hGood hWidth g hg
  obtain ⟨D,_,hR,hO,hW⟩:=frozen_raw_calendar_of_count_list_split p older newer he
  refine ⟨D,?_,?_,?_,?_⟩
  · exact hO.symm ▸ hG
  · exact hO.symm ▸ hE
  · exact hW.symm ▸ hN
  · exact hR.symm ▸ hB

#print axioms literal_raw_calendar_clean_layer_split
end
end JSP960.CriticalQuery.FixedSample

