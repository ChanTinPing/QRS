module

public import TrueFourCycleRestorePrivatePortRebase
public import TrueFourCycleRestorePrivateScoreIdentity
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.ChronologicalScan
open JSP960.BookSingleSurvival.Catalog
open scoped Classical
noncomputable section

def restorePrivateSlot {g : Graph} {J : ℕ} (e : Fin J ↪ HostEdge g) (a : Edge) : Option (Fin J) :=
  if h : ∃ i,(e i).val=a then some h.choose else none

def restorePhysicalPrivateLife {g : Graph} {J : ℕ} (e : Fin J ↪ HostEdge g)
    (life : Fin J→ℝ) (a : Edge) : ℝ :=
  ((restorePrivateSlot e a).map life).getD 0

theorem restore_private_slot_inverse {g : Graph} {J : ℕ} (e : Fin J ↪ HostEdge g) (i : Fin J) :
    restorePrivateSlot e (e i).val=some i := by
  unfold restorePrivateSlot
  have h : ∃ j,(e j).val=(e i).val := ⟨i,rfl⟩
  rw [dite_eq_left h,e.injective (Subtype.ext h.choose_spec)]

theorem restore_private_life_live_slot {g : Graph} {J : ℕ} (e : Fin J ↪ HostEdge g)
    (life : Fin J→ℝ) (i : Fin J) :
    restorePhysicalPrivateLife e life (e i).val=life i := by
  simp [restorePhysicalPrivateLife,restore_private_slot_inverse]

theorem restore_private_life_absent {g : Graph} {J : ℕ} (e : Fin J ↪ HostEdge g)
    (life : Fin J→ℝ) (a : Edge) (ha : a∉g) :
    restorePhysicalPrivateLife e life a=0 := by
  have hNo : ¬∃ i,(e i).val=a := by
    rintro ⟨i,hi⟩
    exact ha (hi ▸ List.mem_toFinset.mp (e i).property)
  simp [restorePhysicalPrivateLife,restorePrivateSlot,hNo]

/-- A chart for all queried physical edges on the initial four labels.
    The absent-edge case uses the scan subset relation and output 0,
    not an extra independent private lifetime. -/
theorem restore_private_life_edge_chart {n J : ℕ} (a b c d : Fin n)
    (g : Graph) (L : List Offer) (prio : Offer→ℝ)
    (es : Fin J ↪ HostEdge g) (life : Fin J→ℝ)
    (hFull : ∀ e : HostEdge g,e.val∈restoreRimSeed g a b c d ↔ ∃ i,es i=e)
    (T : ℝ) (hT : 0≤T)
    (hRead : ∀ i,untouched g L prio (es i).val T ↔ T<life i) :
    ∀ e : Edge,coversFocus (restoreRimVertices a b c d) {e} →
      (untouched g L prio e T ↔ T<restorePhysicalPrivateLife es life e) := by
  intro e hCover
  by_cases he : e∈g
  · have hIn : e∈restoreRimSeed g a b c d := by
      unfold restoreRimSeed JSP960.BookJointSurvival.within
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr he,hCover e (mem_singleton_self e)⟩
    obtain ⟨i,hi⟩ := (hFull ⟨e,List.mem_toFinset.mpr he⟩).mp hIn
    have hEdge : (es i).val=e := congrArg Subtype.val hi
    rw [←hEdge,restore_private_life_live_slot]
    exact hRead i
  · rw [restore_private_life_absent es life e he]
    exact ⟨fun h=>(restore_untouched_of_absent g L prio e T he h).elim,
      fun h=>(not_lt_of_ge hT h).elim⟩

end
end JSP960.TrueFourCycle
